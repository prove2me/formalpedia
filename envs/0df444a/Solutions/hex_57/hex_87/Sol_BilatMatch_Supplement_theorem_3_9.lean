-- Prove2me | solution 1 for BilatMatch.Supplement.theorem_3_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T13:34:18.48476+00:00
-- url     : https://prove2.me/submissions/bc28ebbe-d0dc-4445-8008-134af890aee4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0e.hex_68.Def_BilatMatch_Market
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_e7.hex_6e.Def_BilatMatch_Supplement_IsGridApprox
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses
import Theorems.hex_30.hex_bf.Thm_BilatMatch_lemma_B_9
import Theorems.hex_90.hex_1d.Thm_BilatMatch_lemma_3_8
import Theorems.hex_37.hex_9a.Thm_BilatMatch_Supplement_buyerGrid_extension

open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Push each independent prior forward under its own reporting map. -/
noncomputable def bmMapped (I : Market B S) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) : Market B S :=
  { I with buyerLaw := fun i => (I.buyerLaw i).map (f i), sellerLaw := fun j => (I.sellerLaw j).map (g j) }

def bmMapProfile (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) (θ : Profile B S) : Profile B S :=
  (fun i => f i (θ.1 i), fun j => g j (θ.2 j))

theorem bm_map_preserving (I : Market B S) (hI : I.IsValid) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) :
    MeasurePreserving (bmMapProfile f g) (typeMeasure I) (typeMeasure (bmMapped I f g)) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hb : MeasurePreserving (fun (x : B → ℝ) i => f i (x i))
      (Measure.infinitePi I.buyerLaw) (Measure.infinitePi fun i => (I.buyerLaw i).map (f i)) :=
    ⟨measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i),
      Measure.infinitePi_map_pi I.buyerLaw hf⟩
  have hs : MeasurePreserving (fun (x : S → ℝ) j => g j (x j))
      (Measure.infinitePi I.sellerLaw) (Measure.infinitePi fun j => (I.sellerLaw j).map (g j)) :=
    ⟨measurable_pi_lambda _ fun j => (hg j).comp (measurable_pi_apply j),
      Measure.infinitePi_map_pi I.sellerLaw hg⟩
  exact hb.prod hs
end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

private noncomputable def bmRoundProfileFB (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem bmRoundMeas (I : Market B S) : Measurable (bmRoundProfileFB I) := by
  classical
  unfold bmRoundProfileFB
  refine Measurable.iSup fun M => Measurable.iSup fun _ => Measurable.tsum fun e => ?_
  exact (((measurable_pi_apply e.val.1).comp measurable_fst).sub
    ((measurable_pi_apply e.val.2).comp measurable_snd)).ennreal_ofReal

private theorem bmRoundPoint (I : Market B S) (w v : Profile B S) (d : ℝ)
    (hv : ∀ i j, v.1 i - v.2 j ≤ w.1 i - w.2 j + d) :
    bmRoundProfileFB I v ≤ bmRoundProfileFB I w + Fintype.card (B × S) • ENNReal.ofReal d := by
  classical
  refine iSup₂_le fun M hM => ?_
  let a (e : M) := ENNReal.ofReal (v.1 e.val.1 - v.2 e.val.2)
  let b (e : M) := ENNReal.ofReal (w.1 e.val.1 - w.2 e.val.2)
  have hab (e : M) : a e ≤ b e + ENNReal.ofReal d :=
    (ENNReal.ofReal_le_ofReal (hv e.val.1 e.val.2)).trans ENNReal.ofReal_add_le
  change (∑' e, a e) ≤ _
  calc
    _ ≤ ∑ e, (b e + ENNReal.ofReal d) := by
      rw [tsum_fintype]
      exact Finset.sum_le_sum (fun e _ => hab e)
    _ = (∑' e, b e) + Fintype.card M • ENNReal.ofReal d := by
      simp [tsum_fintype, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (le_iSup₂_of_le M hM le_rfl)
      (nsmul_le_nsmul_left zero_le (Fintype.card_subtype_le (· ∈ M)))

theorem bm_round_fb (I : Market B S) (hI : I.IsValid) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) (db ds : ℝ)
    (hb : ∀ i, ∀ᵐ t ∂I.buyerLaw i, f i t ≤ t ∧ t - f i t ≤ db)
    (hs : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ≤ g j t ∧ g j t - t ≤ ds) :
    FB (bmMapped I f g) ≤ FB I ∧
      FB I ≤ FB (bmMapped I f g) + Fintype.card (B × S) • ENNReal.ofReal (db + ds) := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have hbuyers : ∀ᵐ θ ∂typeMeasure I, ∀ i, f i (θ.1 i) ≤ θ.1 i ∧ θ.1 i - f i (θ.1 i) ≤ db := by
    rw [ae_all_iff]
    intro i
    have hp : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    exact hp.quasiMeasurePreserving.tendsto_ae (hb i)
  have hsellers : ∀ᵐ θ ∂typeMeasure I, ∀ j, θ.2 j ≤ g j (θ.2 j) ∧ g j (θ.2 j) - θ.2 j ≤ ds := by
    rw [ae_all_iff]
    intro j
    have hp : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    exact hp.quasiMeasurePreserving.tendsto_ae (hs j)
  have hmap : FB (bmMapped I f g) =
      ∫⁻ θ, bmRoundProfileFB I (bmMapProfile f g θ) ∂typeMeasure I :=
    ((bm_map_preserving I hI f g hf hg).lintegral_comp (bmRoundMeas I)).symm
  change _ ≤ ∫⁻ θ, bmRoundProfileFB I θ ∂typeMeasure I ∧
      (∫⁻ θ, bmRoundProfileFB I θ ∂typeMeasure I) ≤ _
  rw [hmap]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [hbuyers, hsellers] with θ hθb hθs
    have hr := bmRoundPoint I θ (bmMapProfile f g θ) 0 (fun i j => by
      change f i (θ.1 i) - g j (θ.2 j) ≤ θ.1 i - θ.2 j + 0
      linarith [(hθb i).1, (hθs j).1])
    simpa using hr
  · calc
      _ ≤ ∫⁻ θ, bmRoundProfileFB I (bmMapProfile f g θ) +
          Fintype.card (B × S) • ENNReal.ofReal (db+ds) ∂typeMeasure I := by
        apply lintegral_mono_ae
        filter_upwards [hbuyers,hsellers] with θ hθb hθs
        apply bmRoundPoint
        intro i j
        change θ.1 i - θ.2 j ≤ f i (θ.1 i) - g j (θ.2 j) + (db + ds)
        linarith [(hθb i).2,(hθs j).2]
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

theorem bm_round_fb_real (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j))
    (db ds : ℝ) (hd : 0 ≤ db + ds)
    (hb : ∀ i, ∀ᵐ t ∂I.buyerLaw i, f i t ≤ t ∧ t - f i t ≤ db)
    (hs : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ≤ g j t ∧ g j t - t ≤ ds) :
    FB (bmMapped I f g) < ⊤ ∧
      (FB I).toReal ≤ (FB (bmMapped I f g)).toReal + (Fintype.card (B × S) : ℝ) * (db + ds) := by
  obtain ⟨hlo,hhi⟩ := bm_round_fb I hI f g hf hg db ds hb hs
  have hfin' := hlo.trans_lt hfin
  have hc : Fintype.card (B × S) • ENNReal.ofReal (db+ds) ≠ ⊤ := by
    rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hr := (ENNReal.toReal_le_toReal hfin.ne (ENNReal.add_ne_top.mpr ⟨hfin'.ne,hc⟩)).mpr hhi
  refine ⟨hfin', ?_⟩
  rw [ENNReal.toReal_add hfin'.ne hc, ENNReal.toReal_nsmul, ENNReal.toReal_ofReal hd, nsmul_eq_mul] at hr
  exact hr

end BilatMatch

open MeasureTheory
namespace BilatMatch
open scoped ENNReal

private theorem bm_floor_bdd (G : Finset ℝ) (t : ℝ) :
    BddAbove {d : ℝ | d ∈ G ∧ d ≤ t} := ⟨t, fun _ hd => hd.2⟩

theorem bm_floor_le (G : Finset ℝ) (t : ℝ) (hc : ∃ g ∈ G, g ≤ t) :
    floorTo (G : Set ℝ) t ≤ t := by
  exact csSup_le hc (fun _ hd => hd.2)

theorem bm_floor_meas (G : Finset ℝ) (hG : G.Nonempty) :
    Measurable (floorTo (G : Set ℝ)) := by
  classical
  let m := G.min' hG
  have hmin : m ∈ G := G.min'_mem hG
  let F : ℝ → ℝ := fun t => floorTo (G : Set ℝ) (max t m)
  have hmono : Monotone F := by
    intro t u htu
    change sSup {d : ℝ | d ∈ G ∧ d ≤ max t m} ≤ sSup {d : ℝ | d ∈ G ∧ d ≤ max u m}
    apply csSup_le (show {d : ℝ | d ∈ G ∧ d ≤ max t m}.Nonempty from ⟨m, hmin, le_max_right _ _⟩)
    intro d hd
    exact le_csSup (bm_floor_bdd G _) ⟨hd.1, hd.2.trans (max_le_max_right m htu)⟩
  have heq : floorTo (G : Set ℝ) = (Set.Ici m).piecewise F (fun _ => 0) := by
    ext t
    by_cases ht : m ≤ t
    · simp [ht, F]
    · have he : {d : ℝ | d ∈ (G : Set ℝ) ∧ d ≤ t} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro d hd
        exact ht ((G.min'_le d hd.1).trans hd.2)
      simp only [Set.piecewise, Set.mem_Ici, ht, ↓reduceIte]
      change sSup {d : ℝ | d ∈ (G : Set ℝ) ∧ d ≤ t} = 0
      rw [he, Real.sSup_empty]
  rw [heq]
  exact Measurable.piecewise measurableSet_Ici hmono.measurable measurable_const

theorem bm_seller_natural (α : ℝ) {𝔖 : Set (Measure ℝ)} (h𝔖 : IsSellerClass α 𝔖)
    {μ : Measure ℝ} (hμ : μ ∈ 𝔖) : ∃ D, IsNaturalDomain μ D := by
  rcases (h𝔖 μ hμ).2.1 with h | ⟨l,u,f,h,_⟩
  · exact ⟨atoms μ, Or.inl ⟨h,rfl⟩⟩
  · exact ⟨Set.Icc l u, Or.inr ⟨l,u,f,h,rfl⟩⟩

end BilatMatch

open MeasureTheory Filter BilatMatch
open scoped ENNReal

private theorem bm_grid_reduction (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (𝔖 𝔅 : Set (Measure ℝ)) (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) (hS : ∀ j, I.sellerLaw j ∈ 𝔖)
    (hB : ∀ i, Supplement.IsGridApprox 𝔅 (I.buyerLaw i)) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  classical
  let R : ℝ := Fintype.card (B × S)
  have hbound : ∀ u, ∃ K : ℝ, I.law u (Set.Icc (-K) K)ᶜ = 0 := by
    rintro (i|j)
    · exact (hB i).1
    · exact (h𝔖 _ (hS j)).1
  have hδ (δ : ℝ) (hd : 0 < δ) :
      ((β * ((FB I).toReal - R * δ) : ℝ) : EReal) ≤ Valpha I α := by
    choose G hG hclose hGB using fun i => (hB i).2 δ hd
    let f : B → ℝ → ℝ := fun i => floorTo (G i : Set ℝ)
    let J := I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (f i)) I.sellerLaw)
    have hJB (i : B) : J.buyerLaw i ∈ 𝔅 := hGB i
    have hJS (j : S) : J.sellerLaw j ∈ 𝔖 := hS j
    have hJ : J.IsValid :=
      ⟨hI.family_matching, hI.family_nonempty, hI.family_downward,
        fun i => ((h𝔅 _ (hJB i)).1).1, hI.sellerLaw_prob⟩
    choose DS hDS using fun j => bm_seller_natural α h𝔖 (hJS j)
    let D := Sum.elim (fun i => atoms (J.buyerLaw i)) DS
    have hD : ∀ u, IsNaturalDomain (J.law u) (D u) := by
      rintro (i|j)
      · exact Or.inl ⟨(h𝔅 _ (hJB i)).1,rfl⟩
      · exact hDS j
    obtain ⟨hobj,A,hAd,hAb,hAir,hval,hpos,henv,hK⟩ :=
      lemma_3_8 α β hα hβ 𝔖 𝔅 h𝔖 h𝔅 hbil J hJ hJB hJS D hD
    obtain ⟨A',ha',hb',hr',hg',hrev'⟩ :=
      Supplement.buyerGrid_extension I hI hbound G (fun i => (hclose i).mono fun _ h => h.1) D
        hD A hAd hAb hAir henv hpos hK
    have hm (i : B) : Measurable (f i) := bm_floor_meas (G i) (hG i)
    have hc (i : B) : ∀ᵐ t ∂I.buyerLaw i, f i t ≤ t ∧ t - f i t ≤ δ :=
      (hclose i).mono fun t h => ⟨bm_floor_le _ _ h.1, h.2⟩
    have hmap : bmMapped I f (fun _ => id) = J := by
      simp [bmMapped,J,Market.withLaws]
    have hround := bm_round_fb_real I hI hfin f (fun _ => id) hm (fun _ => measurable_id)
      δ 0 (by simpa using hd.le) hc (fun j => ae_of_all _ (fun t => ⟨le_rfl, by simp⟩))
    rw [hmap, add_zero] at hround
    have hreal := hround.2
    calc
      _ ≤ ((β * (FB J).toReal : ℝ) : EReal) := by
        apply EReal.coe_le_coe_iff.mpr
        apply mul_le_mul_of_nonneg_left _ hβ
        dsimp [R]
        linarith only [hreal]
      _ ≤ ValphaOn J D α := hobj
      _ = ((A.GFT + α * A.Rev : ℝ) : EReal) := hval.symm
      _ ≤ ((A'.GFT + α * A'.Rev : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by rw [hrev']; exact add_le_add_left hg' _)
      _ ≤ Valpha I α := by
        apply le_iSup_of_le A'
        exact le_iSup_of_le (And.intro ha' (And.intro hb' hr')) le_rfl
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hlim : Tendsto (fun n : ℕ => β * ((FB I).toReal - R * d n)) atTop
      (nhds (β * (FB I).toReal)) := by
    have hz : Tendsto d atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := β)).mul
      ((tendsto_const_nhds (x := (FB I).toReal)).sub ((tendsto_const_nhds (x := R)).mul hz))
  exact le_of_tendsto' (EReal.tendsto_coe.mpr hlim)
    (fun n => hδ (d n) (by dsimp [d]; positivity))

private theorem bm_exhaust (T : Type*) [Countable T] :
    ∃ F : ℕ → Finset T, Monotone F ∧ ∀ t, ∃ n, t ∈ F n := by
  classical
  let K := (Set.to_countable (Set.univ : Set T)).finiteExhaustion
  refine ⟨fun n => (K.finite n).toFinset, ?_, ?_⟩
  · intro m n h t ht
    exact (K.finite n).mem_toFinset.mpr (K.mono h ((K.finite m).mem_toFinset.mp ht))
  · intro t
    have ht : t ∈ ⋃ n, K n := by simp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact ⟨n, (K.finite n).mem_toFinset.mpr hn⟩

private theorem bm_restrict_valid {B S : Type*} {I : BilatMatch.Market B S}
    (hI : I.IsValid) (b : Set B) (s : Set S) : (I.restrict b s).IsValid := by
  classical
  refine ⟨?_, ?_, ?_, (fun i => hI.buyerLaw_prob i.val), (fun j => hI.sellerLaw_prob j.val)⟩
  · intro M hM
    obtain ⟨hsub, hpair⟩ := hI.family_matching _ hM
    constructor
    · intro e he
      exact hsub (Set.mem_image_of_mem _ he)
    · intro e he f hf heq
      have hab := hpair _ (Set.mem_image_of_mem _ he) _ (Set.mem_image_of_mem _ hf)
        (heq.imp (congrArg Subtype.val) (congrArg Subtype.val))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
  · obtain ⟨M, hM⟩ := hI.family_nonempty
    refine ⟨∅, ?_⟩
    change Prod.map Subtype.val Subtype.val '' (∅ : Set (b × s)) ∈ I.family
    rw [Set.image_empty]
    exact hI.family_downward M hM ∅ (Set.empty_subset _)
  · intro M hM N hNM
    exact hI.family_downward _ hM _ (Set.image_mono hNM)

open BilatMatch.Supplement in
theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) (hS : ∀ j, I.sellerLaw j ∈ 𝔖) (hB : ∀ i, IsGridApprox 𝔅 (I.buyerLaw i)) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  classical
  obtain ⟨Bn, hBm, hBx⟩ := bm_exhaust B
  obtain ⟨Sn, hSm, hSx⟩ := bm_exhaust S
  obtain ⟨⟨hmono, hlim⟩, _, hlo⟩ :=
    BilatMatch.lemma_B_9 I hI hfin Bn Sn hBm hSm hBx hSx
  apply le_of_tendsto' (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.mul ((ENNReal.tendsto_toReal hfin.ne).comp hlim)))
  intro n
  exact (bm_grid_reduction α β hα hβ 𝔖 𝔅 h𝔖 h𝔅 hbil
    (I.restrict (Bn n : Set B) (Sn n : Set S))
    (bm_restrict_valid hI _ _) (lt_of_le_of_lt (hmono.ge_of_tendsto hlim n) hfin)
    (fun j => hS j.val) (fun i => hB i.val)).trans
    ((hlo n).1 α hα)

