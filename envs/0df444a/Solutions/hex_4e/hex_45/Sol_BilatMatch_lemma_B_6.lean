-- Prove2me | solution 1 for BilatMatch.lemma_B_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T13:35:24.270949+00:00
-- url     : https://prove2.me/submissions/a1e207a9-f416-490b-99e4-9e7746894b0a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0e.hex_68.Def_BilatMatch_Market
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_e7.hex_6e.Def_BilatMatch_Supplement_IsGridApprox
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Theorems.hex_30.hex_e7.Thm_BilatMatch_lemma_B_5
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Theorems.hex_4f.hex_9f.Thm_BilatMatch_finite_grid_optimizer
import Theorems.hex_00.hex_b6.Thm_BilatMatch_lemma_B_4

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

/-- A finite grid quantizer only uses the finite vector of threshold comparisons. -/
theorem bm_meas_floor (G : Finset ℝ) : Measurable (floorTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sSup {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => g.val ≤ t) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Ici
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sSup {x : ℝ | x ∈ G ∧ x ≤ t} = sSup {x : ℝ | ∃ g : G, x = g.val ∧ g.val ≤ t}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_meas_ceil (G : Finset ℝ) : Measurable (ceilTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sInf {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => t ≤ g.val) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Iic
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sInf {x : ℝ | x ∈ G ∧ t ≤ x} = sInf {x : ℝ | ∃ g : G, x = g.val ∧ t ≤ g.val}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_floor_le (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) : floorTo (G : Set ℝ) t ≤ t :=
  csSup_le (by simpa only [Set.nonempty_def, Set.mem_ofPred_eq, Finset.mem_coe] using h)
    (fun _ hx => hx.2)

theorem bm_floor_grid (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) :
    floorTo (G : Set ℝ) t ∈ G := by
  classical
  let T := G.filter (· ≤ t)
  have ht : T.Nonempty := by simpa [T, Finset.Nonempty, and_assoc] using h
  have hmax := Finset.max'_mem T ht
  have hEq : floorTo (G : Set ℝ) t = T.max' ht := by
    refine IsGreatest.csSup_eq ?_
    · exact ⟨Finset.mem_filter.mp hmax, fun x hx => Finset.le_max' T x (Finset.mem_filter.mpr hx)⟩
  rw [hEq]
  exact (Finset.mem_filter.mp hmax).1

theorem bm_floor_finiteSupport (G : Finset ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ t ∂μ, ∃ g ∈ G, g ≤ t) : IsFiniteSupport (μ.map (floorTo (G : Set ℝ))) := by
  have hm := bm_meas_floor G
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,G,?_⟩
  rw [Measure.map_apply hm G.finite_toSet.measurableSet.compl]
  exact mem_ae_iff.mp (h.mono fun t ht => bm_floor_grid G t ht)

end BilatMatch

open MeasureTheory Filter
namespace BilatMatch

def bmLevel (n : ℕ) : ℝ := (n : ℝ) + 1
private def bmLevelZ (n : ℕ) : ℤ := (n : ℤ) + 1
private theorem bm_castLevel (n : ℕ) : (bmLevelZ n : ℝ) = bmLevel n := by
  simp [bmLevelZ, bmLevel]

noncomputable def bmUniformGrid (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-(bmLevelZ n)^2) ((bmLevelZ n)^2)).image (fun k : ℤ => (k : ℝ) / bmLevel n)

private theorem bmLevel_pos (n : ℕ) : 0 < bmLevel n := by unfold bmLevel; positivity

private theorem bm_mem_uniform {n : ℕ} {k : ℤ} (hlo : -((bmLevelZ n)^2) ≤ k)
    (hhi : k ≤ (bmLevelZ n)^2) : (k : ℝ) / bmLevel n ∈ bmUniformGrid n :=
  Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)

theorem bm_grid_endpoints (n : ℕ) :
    -bmLevel n ∈ bmUniformGrid n ∧ bmLevel n ∈ bmUniformGrid n ∧
      (↑(bmUniformGrid n) : Set ℝ) ⊆ Set.Icc (-bmLevel n) (bmLevel n) := by
  have ha := bmLevel_pos n
  have hsq : -(bmLevelZ n)^2 ≤ (bmLevelZ n)^2 := by nlinarith [sq_nonneg (bmLevelZ n)]
  have hmin := bm_mem_uniform (n:=n) le_rfl hsq
  have hmax := bm_mem_uniform (n:=n) hsq le_rfl
  push_cast at hmin hmax
  rw [bm_castLevel] at hmin hmax
  constructor
  · convert hmin using 1
    field_simp
  constructor
  · convert hmax using 1
    field_simp
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
    have hlo' : -(bmLevel n)^2 ≤ (k:ℝ) := by rw [← bm_castLevel]; exact_mod_cast hlo
    have hhi' : (k:ℝ) ≤ (bmLevel n)^2 := by rw [← bm_castLevel]; exact_mod_cast hhi
    exact ⟨(le_div_iff₀ ha).mpr (by nlinarith), (div_le_iff₀ ha).mpr (by nlinarith)⟩

theorem bm_grid_rounding (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-bmLevel n) (bmLevel n)) :
    let G := (bmUniformGrid n : Set ℝ)
    (floorTo G t ∈ G ∧ floorTo G t ≤ t ∧ t - floorTo G t ≤ 1 / bmLevel n) ∧
    (ceilTo G t ∈ G ∧ t ≤ ceilTo G t ∧ ceilTo G t - t ≤ 1 / bmLevel n) := by
  classical
  let a := bmLevel n
  have ha : 0 < a := bmLevel_pos n
  have hlo : -(a^2) ≤ t*a := by nlinarith [mul_le_mul_of_nonneg_right ht.1 ha.le]
  have hhi : t*a ≤ a^2 := by nlinarith [mul_le_mul_of_nonneg_right ht.2 ha.le]
  have hlo' : (↑(-(bmLevelZ n)^2) : ℝ) ≤ t*a := by push_cast; rwa [bm_castLevel]
  have hhi' : t*a ≤ (↑((bmLevelZ n)^2) : ℝ) := by push_cast; rwa [bm_castLevel]
  let lo := ⌊t*a⌋
  let hi := ⌈t*a⌉
  have hl0 := Int.floor_le (t*a)
  have hl1 := Int.lt_floor_add_one (t*a)
  have hu0 := Int.le_ceil (t*a)
  have hu1 := Int.ceil_lt_add_one (t*a)
  have hlG : (lo : ℝ) / a ∈ bmUniformGrid n :=
    bm_mem_uniform (Int.le_floor.mpr hlo') (Int.cast_le.mp (hl0.trans hhi'))
  have huG : (hi : ℝ) / a ∈ bmUniformGrid n :=
    bm_mem_uniform (Int.cast_le.mp (hlo'.trans hu0)) (Int.ceil_le.mpr hhi')
  have hlt : (lo:ℝ)/a ≤ t := (div_le_iff₀ ha).mpr hl0
  have hut : t ≤ (hi:ℝ)/a := (le_div_iff₀ ha).mpr hu0
  have hfl := bm_floor_le (bmUniformGrid n) t ⟨_,hlG,hlt⟩
  have hlf : (lo:ℝ)/a ≤ floorTo (bmUniformGrid n : Set ℝ) t :=
    le_csSup ⟨t,fun _ hx => hx.2⟩ ⟨hlG,hlt⟩
  let T := (bmUniformGrid n).filter (t ≤ ·)
  have htT : T.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨huG,hut⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem T htT)
  have hy : ceilTo (bmUniformGrid n : Set ℝ) t = T.min' htT :=
    IsLeast.csInf_eq ⟨hmin,fun x hx => Finset.min'_le T x (Finset.mem_filter.mpr hx)⟩
  have huf : ceilTo (bmUniformGrid n : Set ℝ) t ≤ (hi:ℝ)/a :=
    csInf_le ⟨t,fun _ hx => hx.2⟩ ⟨huG,hut⟩
  refine ⟨⟨bm_floor_grid (bmUniformGrid n) t ⟨_,hlG,hlt⟩,hfl,?_⟩,
    ⟨hy ▸ hmin.1,hy ▸ hmin.2,?_⟩⟩
  · change t - _ ≤ 1/a
    apply (sub_le_sub_left hlf t).trans
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha]
    linarith
  · change _ - t ≤ 1/a
    apply (sub_le_sub_right huf t).trans
    rw [sub_le_iff_le_add, div_le_iff₀ ha]
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    linarith

end BilatMatch

open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*}

private def bmP (n : ℕ) := proj (-bmLevel n) (bmLevel n)
private theorem bmPm (n : ℕ) : Measurable (bmP n) := by unfold bmP proj; fun_prop
private theorem bmPmem (n : ℕ) (t : ℝ) : bmP n t ∈ Set.Icc (-bmLevel n) (bmLevel n) := by
  have h : 0 ≤ bmLevel n := by unfold bmLevel; positivity
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

noncomputable def bmGridLaw (I : Market B S) (n : ℕ) (u : B ⊕ S) : Measure ℝ :=
  (I.law u).map (roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) u)

private theorem bmGridMapB (n : ℕ) (i : B) :
    roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) (.inl i) =
      floorTo (bmUniformGrid n : Set ℝ) ∘ bmP n := by
  funext x
  simp [roundMap, (bmUniformGrid n).finite_toSet, bmP]

private theorem bmGridMapS (n : ℕ) (j : S) :
    roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) (.inr j) =
      ceilTo (bmUniformGrid n : Set ℝ) ∘ bmP n := by
  funext x
  simp [roundMap, (bmUniformGrid n).finite_toSet, bmP]

theorem bmGridLaw_finite (I : Market B S) (hI : I.IsValid) (n : ℕ) :
    ∀ u, IsProbabilityMeasure (bmGridLaw I n u) ∧
      bmGridLaw I n u (↑(bmUniformGrid n) : Set ℝ)ᶜ = 0 := by
  classical
  let G := (bmUniformGrid n : Set ℝ)
  let r := roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => G)
  have m (u : B ⊕ S) : Measurable (r u) := by
    cases u with
    | inl i => simpa only [r,G,bmGridMapB] using (bm_meas_floor (bmUniformGrid n)).comp (bmPm n)
    | inr j => simpa only [r,G,bmGridMapS] using (bm_meas_ceil (bmUniformGrid n)).comp (bmPm n)
  have mr (u : B ⊕ S) (t : ℝ) : r u t ∈ G := by
    have hk := bm_grid_rounding n (bmP n t) (bmPmem n t)
    cases u with
    | inl i => simpa only [r,G,bmGridMapB,Function.comp_apply] using hk.1.1
    | inr j => simpa only [r,G,bmGridMapS,Function.comp_apply] using hk.2.1
  intro u
  let : IsProbabilityMeasure (I.law u) := by cases u with
    | inl i => exact hI.buyerLaw_prob i
    | inr j => exact hI.sellerLaw_prob j
  refine ⟨Measure.isProbabilityMeasure_map (m u).aemeasurable, ?_⟩
  change (I.law u).map (r u) Gᶜ = 0
  rw [Measure.map_apply (m u) (bmUniformGrid n).finite_toSet.measurableSet.compl]
  exact mem_ae_iff.mp (Filter.Eventually.of_forall (mr u))

private theorem bmGridMarket_eq (I : Market B S) (n : ℕ) :
    bmMapped (I.projected (-bmLevel n) (bmLevel n))
      (fun _ => floorTo (bmUniformGrid n : Set ℝ)) (fun _ => ceilTo (bmUniformGrid n : Set ℝ))
    = I.withLaws (bmGridLaw I n) := by
  classical
  let G := (bmUniformGrid n : Set ℝ)
  have hb (i : B) : ((I.buyerLaw i).map (bmP n)).map (floorTo G) = bmGridLaw I n (.inl i) := by
    rw [Measure.map_map (bm_meas_floor _) (bmPm n)]
    simp only [bmGridLaw, bmGridMapB,Market.law, Sum.elim_inl,G]
  have hs (j : S) : ((I.sellerLaw j).map (bmP n)).map (ceilTo G) = bmGridLaw I n (.inr j) := by
    rw [Measure.map_map (bm_meas_ceil _) (bmPm n)]
    simp only [bmGridLaw, bmGridMapS,Market.law, Sum.elim_inr,G]
  exact congrArg₂ (fun b s => Market.mk I.edges I.family b s) (funext hb) (funext hs)

private theorem bmProjSeq (I : Market B S) [Fintype B] [Fintype S] (hI : I.IsValid) :
    let F := fun n => FB (I.projected (-bmLevel n) (bmLevel n))
    Monotone F ∧ Tendsto F atTop (nhds (FB I)) := by
  apply lemma_B_5 I hI (fun n => -bmLevel n) bmLevel
  · intro n
    unfold bmLevel
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro m n h; unfold bmLevel; exact neg_le_neg (by exact_mod_cast Nat.succ_le_succ h)
  · intro m n h; unfold bmLevel; exact_mod_cast Nat.succ_le_succ h
  · intro u
    apply Filter.Eventually.of_forall
    intro t
    apply tendsto_const_nhds.congr'
    have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (|t| : ℝ)
    filter_upwards [hev] with n hn
    have ht : -bmLevel n ≤ t ∧ t ≤ bmLevel n := by
      unfold bmLevel
      constructor <;> linarith [neg_abs_le t,le_abs_self t]
    simp only [proj, min_eq_right ht.2, max_eq_right ht.1]

theorem bmGridLaw_convergence [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) :
    (∀ n, FB (I.withLaws (bmGridLaw I n)) < ⊤) ∧
    Tendsto (fun n => (FB (I.withLaws (bmGridLaw I n))).toReal) atTop (nhds (FB I).toReal) := by
  let P := fun n => I.projected (-bmLevel n) (bmLevel n)
  let J := fun n => I.withLaws (bmGridLaw I n)
  let d := fun n => 1 / bmLevel n
  let c : ℝ := Fintype.card (B × S)
  obtain ⟨hmono,hcv⟩ := bmProjSeq I hI
  have hF (n : ℕ) : FB (P n) ≤ FB I := hmono.ge_of_tendsto hcv n
  have ha (n : ℕ) : 0 < bmLevel n := by unfold bmLevel; positivity
  have hPn (n : ℕ) : (P n).IsValid := by
    refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,?_,?_⟩
    · intro i; let : IsProbabilityMeasure (I.law (.inl i)) := hI.buyerLaw_prob i
      exact Measure.isProbabilityMeasure_map (bmPm n).aemeasurable
    · intro j; let : IsProbabilityMeasure (I.law (.inr j)) := hI.sellerLaw_prob j
      exact Measure.isProbabilityMeasure_map (bmPm n).aemeasurable
  have haep (μ : Measure ℝ) (n : ℕ) :
      ∀ᵐ t ∂(μ.map (bmP n)), t ∈ Set.Icc (-bmLevel n) (bmLevel n) :=
    (ae_map_iff (bmPm n).aemeasurable measurableSet_Icc).mpr
      (Filter.Eventually.of_forall (bmPmem n))
  have hbell (n : ℕ) :
      FB (J n) ≤ FB (P n) ∧ (FB (P n)).toReal ≤ (FB (J n)).toReal + c * (d n + d n) := by
    let G := (bmUniformGrid n : Set ℝ)
    have hb (i : B) : ∀ᵐ t ∂(P n).buyerLaw i, floorTo G t ≤ t ∧ t - floorTo G t ≤ d n :=
      (haep (I.buyerLaw i) n).mono fun t ht => (bm_grid_rounding n t ht).1.2
    have hs (j : S) : ∀ᵐ t ∂(P n).sellerLaw j, t ≤ ceilTo G t ∧ ceilTo G t - t ≤ d n :=
      (haep (I.sellerLaw j) n).mono fun t ht => (bm_grid_rounding n t ht).2.2
    rw [show J n = _ from (bmGridMarket_eq I n).symm]
    refine ⟨(bm_round_fb (P n) (hPn n) _ _ (fun _ => bm_meas_floor _) (fun _ => bm_meas_ceil _)
      _ _ hb hs).1,
      (bm_round_fb_real (P n) (hPn n) ((hF n).trans_lt hfin) _ _ (fun _ => bm_meas_floor _)
        (fun _ => bm_meas_ceil _) _ _ ?_ hb hs).2⟩
    exact add_nonneg (one_div_nonneg.mpr (ha n).le) (one_div_nonneg.mpr (ha n).le)
  have hJN (n : ℕ) := (hbell n).1.trans_lt ((hF n).trans_lt hfin)
  refine ⟨hJN, ?_⟩
  have hpc := (ENNReal.tendsto_toReal hfin.ne).comp hcv
  have hd : Tendsto d atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : Tendsto (fun n => c * (d n + d n)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (hd.add hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => (FB (P n)).toReal - c * (d n + d n))
    (h := fun n => (FB (P n)).toReal)
  · simpa using hpc.sub hzero
  · exact hpc
  · intro n; exact sub_le_iff_le_add.mpr (hbell n).2
  · intro n; exact (ENNReal.toReal_le_toReal (hJN n).ne ((hF n).trans_lt hfin).ne).mpr (hbell n).1

end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*}

private noncomputable def bm6Score (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem bm6_x_le_one {I : Market B S} (A : Mechanism I) (θ : Profile B S) (e : B × S) :
    A.x e θ ≤ 1 := by
  unfold Mechanism.x
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

private theorem bm6_edge_bound {I : Market B S} (A : Mechanism I) (ha : A.PosSurplusOn Set.univ)
    (θ : Profile B S) (e : B × S) :
    ENNReal.ofReal |(θ.1 e.1 - θ.2 e.2) * A.x e θ| ≤ bm6Score I θ := by
  classical
  by_cases h : ∃ ω, e ∈ A.alloc θ ω
  · obtain ⟨ω,hω⟩ := h
    have hz : 0 ≤ θ.1 e.1 - θ.2 e.2 := sub_nonneg.mpr (ha θ (Set.mem_univ _) ω e hω).le
    have hx : 0 ≤ A.x e θ := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (mul_nonneg hz hx)]
    calc
      _ ≤ ENNReal.ofReal (θ.1 e.1 - θ.2 e.2) :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hz (bm6_x_le_one A θ e))
      _ ≤ ∑' t : A.alloc θ ω, ENNReal.ofReal (θ.1 t.val.1 - θ.2 t.val.2) :=
        ENNReal.le_tsum (f := fun t : A.alloc θ ω => ENNReal.ofReal (θ.1 t.val.1 - θ.2 t.val.2)) ⟨e,hω⟩
      _ ≤ _ := le_iSup₂_of_le (A.alloc θ ω) (A.alloc_mem θ ω) le_rfl
  · have he : {ω : unitInterval | e ∈ A.alloc θ ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun ω hω => h ⟨ω,hω⟩)
    simp [Mechanism.x, he]

private theorem bm6_x_meas {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

private theorem bm6_edge_meas {I : Market B S} (A : Mechanism I) (e : B × S) :
    Measurable (fun θ : Profile B S => (θ.1 e.1 - θ.2 e.2) * A.x e θ) :=
  (((measurable_pi_apply e.1).comp measurable_fst).sub ((measurable_pi_apply e.2).comp measurable_snd)).mul
    (bm6_x_meas A e)

theorem bm6_gains_finite [Fintype B] [Fintype S] {I : Market B S} (hfin : FB I < ⊤)
    (A : Mechanism I) (ha : A.PosSurplusOn Set.univ) :
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.val.1 - θ.2 e.val.2) * A.x e θ|
      ∂typeMeasure I) < ⊤ := by
  classical
  simp_rw [tsum_fintype]
  rw [lintegral_finsetSum]
  · apply ENNReal.sum_lt_top.mpr
    intro e _
    exact (lintegral_mono (fun θ => bm6_edge_bound A ha θ e)).trans_lt hfin
  · intro e _
    exact (bm6_edge_meas A e).abs.ennreal_ofReal


private theorem bm6_paymap {I : Market B S} (A : Mechanism I) :
    Measurable (fun θ u => A.pay θ u) := measurable_pi_lambda _ A.pay_meas

private theorem bm6_payabs [Fintype B] [Fintype S] {I : Market B S} (A : Mechanism I) :
    (∫⁻ θ, ∑' u : B ⊕ S, ENNReal.ofReal |A.pay θ u| ∂typeMeasure I) =
      ∫⁻ p, ∑' u : B ⊕ S, ENNReal.ofReal |p u| ∂A.payLaw := by
  classical
  symm
  apply lintegral_map _ (bm6_paymap A)
  exact Measurable.tsum (fun u => (measurable_pi_apply u).abs.ennreal_ofReal)

private theorem bm6_rev [Fintype B] [Fintype S] {I : Market B S} (A : Mechanism I) :
    A.Rev = ∫ p, ∑' u : B ⊕ S, p u ∂A.payLaw := by
  classical
  symm
  exact integral_map (bm6_paymap A).aemeasurable (Measurable.tsum (fun u => measurable_pi_apply u)).aestronglyMeasurable

theorem bm6_transfer_objective [Fintype B] [Fintype S] {I J : Market B S} (hfin : FB I < ⊤)
    (D : B ⊕ S → Set ℝ) (A : Mechanism J) (A' : Mechanism I) (had : A.Admissible)
    (hpos : A.PosSurplusOn (domainProfiles D)) (hext : IsPaymentPreservingExtension D A A')
    (hn : ∀ᵐ θ ∂typeMeasure I, 0 ≤ A'.gftIntegrand θ)
    (hgain : ENNReal.ofReal A.GFT ≤ ∫⁻ θ, ENNReal.ofReal (A'.gftIntegrand θ) ∂typeMeasure I)
    (α : ℝ) : ((A.GFT + α * A.Rev : ℝ) : EReal) ≤ Valpha I α := by
  classical
  obtain ⟨hint,hbic,hiir,hpay,hpositive⟩ := hext
  have hgf := bm6_gains_finite hfin A' (hpositive hpos)
  have had' : A'.Admissible := ⟨by
    rw [bm6_payabs A',hpay,← bm6_payabs A]
    exact had.1, hgf,hint⟩
  have hrev : A'.Rev = A.Rev := (bm6_rev A').trans ((hpay ▸ (bm6_rev A).symm))
  have hgm : Measurable A'.gftIntegrand := Measurable.tsum (fun e => bm6_edge_meas A' e)
  have hgi : (∫⁻ θ, ENNReal.ofReal (A'.gftIntegrand θ) ∂typeMeasure I) < ⊤ := by
    apply lt_of_le_of_lt _ hgf
    apply lintegral_mono
    intro θ
    simp only [Mechanism.gftIntegrand,tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun _ _ => le_abs_self _)
  have hg : A.GFT ≤ A'.GFT := by
    change A.GFT ≤ ∫ θ, A'.gftIntegrand θ ∂typeMeasure I
    rw [integral_eq_lintegral_of_nonneg_ae hn hgm.aestronglyMeasurable]
    exact (ENNReal.ofReal_le_iff_le_toReal hgi.ne).mp hgain
  unfold Valpha ValphaOn
  apply le_iSup_of_le A'
  apply le_iSup_of_le (And.intro had' (And.intro hbic hiir))
  rw [hrev]
  exact EReal.coe_le_coe_iff.mpr (add_le_add_left hg _)
end BilatMatch

open MeasureTheory Filter
namespace BilatMatch

variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm6_grid_objective (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (α : ℝ) (hα : 0 ≤ α) (L U : ℝ) (hLU : L ≤ U) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, (D u).Finite ∧ L ∈ D u ∧ U ∈ D u ∧ D u ⊆ Set.Icc L U)
    (G : B ⊕ S → Measure ℝ) (hG : ∀ u, IsProbabilityMeasure (G u)) (hGD : ∀ u, G u (D u)ᶜ = 0)
    (hmap : ∀ u, G u = (I.law u).map (roundMap L U D u)) :
    Valpha (I.withLaws G) α ≤ Valpha I α := by
  let J := I.withLaws G
  have hJ : J.IsValid := ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,
     fun i => hG (.inl i), fun j => hG (.inr j)⟩
  have hJD : ∀ u, J.law u (D u)ᶜ = 0 := fun u => by cases u <;> exact hGD _
  obtain ⟨A,hA,hB,hS,he,hpos,hobj⟩ := finite_grid_optimizer J hJ α hα L U hLU D hD hJD
  obtain ⟨A',hx,hn,hg⟩ := (lemma_B_4 I hI L U hLU G hG D (fun u => Or.inl (hD u)) hGD
    A hB hS he).2.1 hmap hpos
  exact hobj.trans (bm6_transfer_objective hfin D A A' hA hpos hx hn hg α)

theorem bm6_from_grids (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (α β : ℝ) (hα : 0 ≤ α)
    (hdisc : ∀ (GB : B → Measure ℝ) (GS : S → Measure ℝ),
        (∀ i, IsFiniteSupport (GB i)) → (∀ j, IsFiniteSupport (GS j)) →
          let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
          FB J < ⊤ → ((β * (FB J).toReal : ℝ) : EReal) ≤ Valpha J α)
    (L U : ℕ → ℝ) (D : ℕ → B ⊕ S → Set ℝ) (G : ℕ → B ⊕ S → Measure ℝ)
    (hLU : ∀ n, L n ≤ U n)
    (hD : ∀ n u, (D n u).Finite ∧ L n ∈ D n u ∧ U n ∈ D n u ∧ D n u ⊆ Set.Icc (L n) (U n))
    (hG : ∀ n u, IsFiniteSupport (G n u)) (hGD : ∀ n u, G n u (D n u)ᶜ = 0)
    (hmap : ∀ n u, G n u = (I.law u).map (roundMap (L n) (U n) (D n) u))
    (hGfin : ∀ n, FB (I.withLaws (G n)) < ⊤)
    (hlim : Tendsto (fun n => (FB (I.withLaws (G n))).toReal) atTop (nhds (FB I).toReal)) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  apply le_of_tendsto' (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul hlim))
  intro n
  exact (hdisc (fun i => G n (.inl i)) (fun j => G n (.inr j))
    (fun i => hG n (.inl i)) (fun j => hG n (.inr j)) (hGfin n)).trans
    (bm6_grid_objective I hI hfin α hα (L n) (U n) (hLU n) (D n) (hD n) (G n)
      (fun u => (hG n u).1) (hGD n) (hmap n))
end BilatMatch

open MeasureTheory BilatMatch
theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤)
    (hdiscrete :
      ∀ (GB : B → Measure ℝ) (GS : S → Measure ℝ),
        (∀ i, IsFiniteSupport (GB i)) → (∀ j, IsFiniteSupport (GS j)) →
          let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
          FB J < ⊤ → ((β * (FB J).toReal : ℝ) : EReal) ≤ Valpha J α) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  obtain ⟨hfin',hlim⟩ := bmGridLaw_convergence I hI hfin
  apply bm6_from_grids I hI hfin α β hα hdiscrete (fun n => -bmLevel n) bmLevel
    (fun n _ => (bmUniformGrid n : Set ℝ)) (bmGridLaw I)
    (fun n => neg_le_self (by unfold bmLevel; positivity))
    (fun n _ => ⟨(bmUniformGrid n).finite_toSet, bm_grid_endpoints n⟩)
    (fun n u => ⟨(bmGridLaw_finite I hI n u).1, bmUniformGrid n, (bmGridLaw_finite I hI n u).2⟩)
    (fun n u => (bmGridLaw_finite I hI n u).2) (fun _ _ => rfl) hfin' hlim
