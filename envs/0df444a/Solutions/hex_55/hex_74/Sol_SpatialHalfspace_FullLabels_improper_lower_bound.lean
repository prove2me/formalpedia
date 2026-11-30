-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.improper_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:45.463566+00:00
-- url     : https://prove2.me/submissions/33d832c0-05af-431c-ab83-6fb79f64e6f2

import Theorems.hex_b3.hex_87.Thm_SpatialHalfspace_FullLabels_cut_info_bound_nn
import Theorems.hex_06.hex_93.Thm_SpatialHalfspace_FullLabels_lemma_D_1
import Theorems.hex_bb.hex_f6.Thm_SpatialHalfspace_FullLabels_lemma_4_2

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace

namespace ILBAux
open SpatialHalfspace.FullLabels

variable {D : ℕ}

lemma PT_eq (σ : Term D → Bool) (u : Term D) :
    PT D (fun e => σ (e, false)) u = PT D (fun _ => σ u) u := by
  obtain ⟨e, b⟩ := u
  cases b <;> simp [PT]

lemma atom_map_fst {d : ℕ} (m : ℝ) (x : Vec d) (η : ℝ) (hm : 0 ≤ m) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (atom m x η).map Prod.fst = ENNReal.ofReal m • Measure.dirac x := by
  unfold atom
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, ← add_smul,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hm (by linarith))]
  congr 2; ring

lemma consts : zeta = 55 / 64 ∧ alpha = 1 / 64 ∧ rho = 1 / 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [zeta, alpha, rho] <;> norm_num

lemma PT_map (σ : Fin (D / 2) → Bool) (u : Term D) :
    (PT D σ u).map Prod.fst = muD D u := by
  obtain ⟨hz, ha, hr⟩ := consts
  have hη : (0 : ℝ) ≤ (if u.2 then 1 / 2 else bitR (σ u.1)) ∧ (if u.2 then 1 / 2 else bitR (σ u.1)) ≤ (1:ℝ) := by
    split_ifs
    · norm_num
    · unfold bitR; split_ifs <;> norm_num
  unfold PT muD
  rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
    Measure.map_add _ _ measurable_fst,
    atom_map_fst _ _ _ (by rw [hz]; norm_num) le_rfl (by norm_num),
    atom_map_fst _ _ _ (by rw [ha]; norm_num) hη.1 hη.2,
    atom_map_fst _ _ _ (by rw [hr]; norm_num) hη.1 hη.2,
    atom_map_fst _ _ _ (by rw [hr]; norm_num) hη.1 hη.2]

lemma PT_mem_env (σ : Fin (D / 2) → Bool) : PT D σ ∈ env (muD D) := by
  intro u
  refine ⟨⟨?_⟩, PT_map σ u⟩
  obtain ⟨hz, ha, hr⟩ := consts
  have h := congrArg (fun μ : Measure (Vec D) => μ Set.univ) (PT_map σ u)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  rw [h]
  unfold muD
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by rw [hz]; norm_num) (by rw [ha]; norm_num),
    ← ENNReal.ofReal_add (by rw [hz, ha]; norm_num) (by rw [hr]; norm_num),
    ← ENNReal.ofReal_add (by rw [hz, ha, hr]; norm_num) (by rw [hr]; norm_num), hz, ha, hr]
  norm_num

/-- sample kernel -/
noncomputable def κS (u : Term D) (b : Bool) : Measure (SampleInp D) :=
  iidStream (PT D (fun _ => b) u)

instance κS_prob (u : Term D) (b : Bool) : IsProbabilityMeasure (κS u b) := by
  have := (PT_mem_env (D := D) (fun _ => b) u).1
  unfold κS iidStream; infer_instance

noncomputable def κK (u : Term D) (b : Bool) : Measure (KernelInp D) :=
  Measure.dirac (kernelOf (PT D (fun _ => b) u))

instance κK_prob (u : Term D) (b : Bool) : IsProbabilityMeasure (κK u b) := by
  unfold κK; infer_instance

lemma sample_law (σ : Term D → Bool) :
    (sampleModel : InputModel D (Term D) (SampleInp D)) (PT D fun e => σ (e, false)) =
      Measure.pi fun u => κS u (σ u) := by
  show Measure.infinitePi (fun u => iidStream (PT D (fun e => σ (e, false)) u)) = _
  have : (fun u => iidStream (PT D (fun e => σ (e, false)) u)) = fun u => κS u (σ u) := by
    funext u; unfold κS; rw [PT_eq]
  rw [this, Measure.infinitePi_eq_pi]

lemma kernel_law (σ : Term D → Bool) :
    (kernelModel : InputModel D (Term D) (KernelInp D)) (PT D fun e => σ (e, false)) =
      Measure.pi fun u => κK u (σ u) := by
  show Measure.dirac (fun u => kernelOf (PT D (fun e => σ (e, false)) u)) = _
  have : (fun u => κK u (σ u)) = fun u => Measure.dirac (kernelOf (PT D (fun e => σ (e, false)) u)) := by
    funext u; unfold κK; rw [PT_eq]
  rw [this, ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]


/-- the bit-carrying terminals `(e, 0)` -/
def Qset (D : ℕ) : Finset (Term D) := Finset.univ.filter fun u => u.2 = false

/-- the root estimate of the bits: `ĥ(z_{e,0})` -/
noncomputable def est (h : Vec D → Bool) (u : Term D) : Bool := h (zpt u.1 false)

lemma card_Qset (D : ℕ) : (Qset D).card = D / 2 := by
  have : (Qset D) = (Finset.univ : Finset (Fin (D / 2))) ×ˢ {false} := by
    ext ⟨e, b⟩; simp [Qset]
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton, mul_one]

lemma card_err (h : Vec D → Bool) (σ : Term D → Bool) :
    ((Qset D).filter fun u => est h u ≠ σ u).card =
      (Finset.univ.filter fun e : Fin (D / 2) => h (zpt e false) ≠ σ (e, false)).card := by
  have : ((Qset D).filter fun u => est h u ≠ σ u) =
      (Finset.univ.filter fun e : Fin (D / 2) => h (zpt e false) ≠ σ (e, false)).map
        ⟨fun e : Fin (D / 2) => (e, false), fun a b h => by simpa using h⟩ := by
    ext u
    rcases u with ⟨e, b⟩
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Qset, est, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨e, h2, rfl⟩
    · rintro ⟨a, h2, h3⟩
      have h3' : (a, false) = (e, b) := h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3'
      exact ⟨rfl, h2⟩
  rw [this, Finset.card_map]

lemma rec_of_success {p : ℕ} {S : Substrate p (Term D)} {Inp : Type} [MeasurableSpace Inp]
    (Pr : Protocol S Inp (Vec D → Bool)) (hD : 2 ≤ D) (hL : Pr.IsLearner false) (ε : ℝ)
    (hε : ε ≤ epsStar) (σ : Term D → Bool) :
    Pr.successSet (PT D fun e => σ (e, false)) ε ⊆
      {xR | ((Qset D).filter fun u => est (Pr.rootOutput xR.1 xR.2) u ≠ σ u).card ≤ D / 2 / 16} := by
  intro xR hxR
  simp only [Protocol.successSet, Set.mem_ofPred_eq] at hxR ⊢
  have hm : Measurable (Pr.rootOutput xR.1 xR.2) :=
    hL.measurable_output.comp measurable_prodMk_left
  have hD1 := (lemma_D_1 D hD (fun e => σ (e, false))).2.2.2.2 _ hm
  rw [card_err]
  set c := (Finset.univ.filter fun e : Fin (D / 2) => Pr.rootOutput xR.1 xR.2 (zpt e false) ≠ σ (e, false)).card
  have hsum : ∑ e : Fin (D / 2), bitR (decide (Pr.rootOutput xR.1 xR.2 (zpt e false) ≠ σ (e, false))) = c := by
    simp only [bitR, decide_eq_true_eq]
    rw [Finset.sum_boole]
  rw [hsum] at hD1
  obtain ⟨hz, ha, hr⟩ := consts
  have hεs : ε ≤ 1 / 512 := by rw [epsStar, ha] at hε; linarith
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have : 1 ≤ D / 2 := by omega
    exact_mod_cast this
  rw [hr] at hD1
  have h1 : 1 / 16 / (2 * ((D / 2 : ℕ) : ℝ)) * c ≤ 1 / 512 := by linarith
  have h2 : (c : ℝ) * 16 ≤ ((D / 2 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : c * 16 ≤ D / 2 := by exact_mod_cast h2
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 h3

lemma ball_card {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Bool) (r : ℕ) :
    ((Finset.univ.filter fun ψ : ι → Bool => hammingDist ψ c ≤ r).card : ℝ) ≤
      8 ^ r * (8 / 7) ^ (Fintype.card ι) := by
  set k := Fintype.card ι
  let f : (ι → Bool) → ℝ := fun ψ => ∏ i, (if ψ i = c i then (7 / 8 : ℝ) else 1 / 8)
  have hsum : ∑ ψ, f ψ = 1 := by
    have := (Fintype.prod_sum (fun (i : ι) (b : Bool) => if b = c i then (7 / 8 : ℝ) else 1 / 8)).symm
    simp only [f]; rw [this]
    refine Finset.prod_eq_one fun i _ => ?_
    cases c i <;> simp <;> norm_num
  have hlow : ∀ ψ, hammingDist ψ c ≤ r → (1 / 8 : ℝ) ^ r * (7 / 8) ^ k ≤ f ψ := by
    intro ψ hψ
    simp only [f]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ψ i ≠ c i)]
    have e1 : ∏ i ∈ Finset.univ.filter (fun i => ψ i ≠ c i), (if ψ i = c i then (7 / 8 : ℝ) else 1 / 8)
        = (1 / 8) ^ hammingDist ψ c := by
      rw [Finset.prod_congr rfl (g := fun _ => (1 / 8 : ℝ)), Finset.prod_const]; rfl
      intro i hi; simp at hi; simp [hi]
    have e2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ ψ i ≠ c i), (if ψ i = c i then (7 / 8 : ℝ) else 1 / 8)
        = (7 / 8) ^ (Finset.univ.filter (fun i => ¬ ψ i ≠ c i)).card := by
      rw [Finset.prod_congr rfl (g := fun _ => (7 / 8 : ℝ)), Finset.prod_const]
      intro i hi; simp at hi; simp [hi]
    rw [e1, e2]
    have hc : (Finset.univ.filter (fun i => ¬ ψ i ≠ c i)).card ≤ k :=
      le_trans (Finset.card_filter_le _ _) (by simp [k])
    apply mul_le_mul
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hψ
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    · positivity
    · positivity
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ r * (7 / 8) ^ k := by positivity
  have : ((Finset.univ.filter fun ψ : ι → Bool => hammingDist ψ c ≤ r).card : ℝ) *
      ((1 / 8 : ℝ) ^ r * (7 / 8) ^ k) ≤ 1 := by
    have key : ∑ _ ∈ Finset.univ.filter (fun ψ : ι → Bool => hammingDist ψ c ≤ r),
        ((1 / 8 : ℝ) ^ r * (7 / 8) ^ k) ≤ 1 := by
      calc ∑ _ ∈ Finset.univ.filter (fun ψ : ι → Bool => hammingDist ψ c ≤ r), ((1 / 8 : ℝ) ^ r * (7 / 8) ^ k)
          ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : ι → Bool => hammingDist ψ c ≤ r), f ψ :=
            Finset.sum_le_sum fun ψ hψ => hlow ψ (by simpa using hψ)
        _ ≤ ∑ ψ, f ψ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ψ _ _ => by simp only [f]; exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num)
        _ = 1 := hsum
    rw [Finset.sum_const, nsmul_eq_mul] at key
    exact key
  have e : (8 : ℝ) ^ r * (8 / 7) ^ k = 1 / ((1 / 8 : ℝ) ^ r * (7 / 8) ^ k) := by
    rw [one_div, mul_inv, ← inv_pow, ← inv_pow]; norm_num
  rw [e, le_div_iff₀ hpos]; exact this

lemma logb_bound (r k : ℕ) :
    Real.logb 2 (8 ^ r * (8 / 7) ^ k) ≤ 3 * r + k / 5 := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
  have h8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have h87 : Real.logb 2 (8 / 7) ≤ 1 / 5 := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have : Real.log ((8 / 7 : ℝ) ^ 5) ≤ Real.log 2 := Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; linarith
  rw [h8]
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith


open Classical in
lemma terminals_in_ball {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) (t : ℝ) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun u => S.ι u ∈ S.ball t).card : ℝ) ≤ (2 * t + 1) ^ p := by
  set g : U → Phys p := fun u => S.φ (S.ι u) with hg
  have ginj : Function.Injective g := by
    intro u v h
    by_contra hne
    have := S.unit_sep u v hne
    have h' : S.φ (S.ι u) = S.φ (S.ι v) := h
    rw [h', dist_self] at this; linarith
  have hA : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, x ≠ y → 1 ≤ dist x y := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    exact S.unit_sep u v (fun h => hne (h ▸ rfl))
  obtain ⟨hfin, hcard⟩ := (lemma_4_2 p).1 (Set.range g) hA (S.φ S.root) t ht
  have hsub : g '' ↑(Finset.univ.filter fun u => S.ι u ∈ S.ball t) ⊆
      Set.range g ∩ Metric.closedBall (S.φ S.root) t := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Finset.coe_filter] at hu
    have hu' : S.ι u ∈ S.ball t := by simpa using hu
    refine ⟨⟨u, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall]; exact hu'
  calc ((Finset.univ.filter fun u => S.ι u ∈ S.ball t).card : ℝ)
      = ((g '' ↑(Finset.univ.filter fun u => S.ι u ∈ S.ball t)).ncard : ℝ) := by
        rw [Set.ncard_image_of_injective _ ginj, Set.ncard_coe_finset]
    _ ≤ ((Set.range g ∩ Metric.closedBall (S.φ S.root) t).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ _ := hcard

open Classical in
lemma k_bound {p : ℕ} (S : Substrate p (Term D)) (W : Set (Fin S.N)) :
    ((D / 2 : ℕ) : ℝ) - ((Finset.univ.filter fun u => S.ι u ∈ W).card : ℝ) ≤
      (Fintype.card {u // u ∈ Qset D ∧ S.ι u ∉ W} : ℝ) := by
  rw [Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := Qset D) (fun u => S.ι u ∈ W)
  have h2 : ((Qset D).filter fun u => S.ι u ∈ W).card ≤ (Finset.univ.filter fun u => S.ι u ∈ W).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h3 : ((Qset D).filter fun u => ¬ S.ι u ∈ W).card ≤
      (Finset.univ.filter fun u => u ∈ Qset D ∧ S.ι u ∉ W).card := by
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, hu⟩
  rw [card_Qset] at h1
  have : (D / 2 : ℕ) ≤ (Finset.univ.filter fun u => S.ι u ∈ W).card +
      (Finset.univ.filter fun u => u ∈ Qset D ∧ S.ι u ∉ W).card := by omega
  have : ((D / 2 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun u => S.ι u ∈ W).card : ℝ) +
      ((Finset.univ.filter fun u => u ∈ Qset D ∧ S.ι u ∉ W).card : ℝ) := by exact_mod_cast this
  linarith

lemma cutTraffic_ball_meas {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type}
    [MeasurableSpace Inp] (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)) :
    Measurable fun t : ℝ => Pr.cutTraffic ν (S.ball t) := by
  classical
  unfold Protocol.cutTraffic
  refine Finset.measurable_sum _ fun e _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {t : ℝ | e ∈ S.boundary (S.ball t)} =
      (Set.Ici (S.rootDist e.1.1) ∩ (Set.Ici (S.rootDist e.1.2))ᶜ) ∪
        ((Set.Ici (S.rootDist e.1.1))ᶜ ∩ Set.Ici (S.rootDist e.1.2)) := by
    ext t; simp [Substrate.boundary, Substrate.ball]
  rw [this]
  exact ((measurableSet_Ici.inter measurableSet_Ici.compl).union
    (measurableSet_Ici.compl.inter measurableSet_Ici))


lemma ball_radius_bound (p : ℕ) (hp : 1 ≤ p) (q t : ℝ) (hq1 : (2 : ℝ) ^ (p + 1) ≤ q)
    (ht0 : 0 ≤ t) (ht : t ≤ (q / 2) ^ (1 / (p : ℝ)) / 4) : (2 * t + 1) ^ p ≤ q / 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hq2 : (2 : ℝ) ^ p ≤ q / 2 := by rw [pow_succ] at hq1; linarith
  set s := (q / 2) ^ (1 / (p : ℝ))
  have hs2 : 2 ≤ s := by
    have : ((2 : ℝ) ^ p) ^ (1 / (p : ℝ)) ≤ s :=
      Real.rpow_le_rpow (by positivity) hq2 (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0,
      Real.rpow_one] at this
  have h1 : 2 * t + 1 ≤ s := by linarith
  have hspow : s ^ p = q / 2 := by
    simp only [s]
    rw [one_div, Real.rpow_inv_natCast_pow (by linarith [pow_pos (by norm_num : (0:ℝ) < 2) p]) (by omega)]
  calc (2 * t + 1) ^ p ≤ s ^ p := pow_le_pow_left₀ (by linarith) h1 p
    _ = q / 2 := hspow

lemma final_arith (p : ℕ) (hp : 1 ≤ p) (q : ℝ) (hq : 0 < q) :
    1 / 100 * q ^ (1 + 1 / (p : ℝ)) ≤ q / 10 * ((q / 2) ^ (1 / (p : ℝ)) / 4) := by
  have he : 1 / (p : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [div_le_one (by linarith)]; exact this
  rw [Real.rpow_add hq, Real.rpow_one, Real.div_rpow hq.le (by norm_num)]
  have h2 : (2 : ℝ) ^ (1 / (p : ℝ)) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (p : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _ = 2 := Real.rpow_one 2
  have h2p : 0 < (2 : ℝ) ^ (1 / (p : ℝ)) := by positivity
  have hqp : 0 ≤ q ^ (1 / (p : ℝ)) := by positivity
  have : q ^ (1 / (p : ℝ)) / 2 ≤ q ^ (1 / (p : ℝ)) / (2 : ℝ) ^ (1 / (p : ℝ)) :=
    div_le_div_of_nonneg_left hqp h2p h2
  nlinarith

open Classical in
lemma core {p : ℕ} (hp : 1 ≤ p) {D : ℕ} (hq1 : (2 : ℝ) ^ (p + 1) ≤ ((D / 2 : ℕ) : ℝ))
    (hq2 : (30 : ℝ) ≤ ((D / 2 : ℕ) : ℝ)) (ε : ℝ) (hε : ε ≤ epsStar) (S : Substrate p (Term D))
    {Inp : Type} [MeasurableSpace Inp] (Pr : Protocol S Inp (Vec D → Bool))
    (κ : Term D → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b))
    (hL : Pr.IsLearner false)
    (hlegal : ∀ σ : Term D → Bool, Pr.Legal (Measure.pi fun u => κ u (σ u)))
    (hsucc : ∀ σ : Term D → Bool, ENNReal.ofReal (2 / 3) ≤
      ((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw) (Pr.successSet (PT D fun e => σ (e, false)) ε)) :
    ENNReal.ofReal (1 / 100 * ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
      ((Fintype.card (Term D → Bool) : ℝ≥0∞))⁻¹ *
        ∑ σ : Term D → Bool, Pr.BM (Measure.pi fun u => κ u (σ u)) := by
  set q : ℝ := ((D / 2 : ℕ) : ℝ) with hqdef
  have hD : 2 ≤ D := by
    have : (30 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := hq2
    have : 30 ≤ D / 2 := by exact_mod_cast this
    omega
  have hqpos : 0 < q := by linarith
  set N : ℝ≥0∞ := ((Fintype.card (Term D → Bool) : ℝ≥0∞))⁻¹ with hN
  have hrec : ∀ σ : Term D → Bool, ENNReal.ofReal (2 / 3) ≤
      ((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw)
        {xR | ((Qset D).filter fun u => est (Pr.rootOutput xR.1 xR.2) u ≠ σ u).card ≤ D / 2 / 16} :=
    fun σ => (hsucc σ).trans (measure_mono (rec_of_success Pr hD hL ε hε σ))
  have hest : ∀ u, Measurable fun xR : (Term D → Inp) × Pr.Tape => est (Pr.rootOutput xR.1 xR.2) u :=
    fun u => hL.measurable_output.comp (measurable_id.prodMk measurable_const)
  set t0 : ℝ := (q / 2) ^ (1 / (p : ℝ)) / 4 with ht0
  have hr : (((D / 2 / 16 : ℕ)) : ℝ) ≤ q / 16 := by
    rw [hqdef, le_div_iff₀ (by norm_num)]
    have : D / 2 / 16 * 16 ≤ D / 2 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hcut : ∀ t ∈ Set.Ioc (0 : ℝ) t0, ENNReal.ofReal (q / 10) ≤
      N * ∑ σ : Term D → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) := by
    intro t ht
    have hW : S.root ∈ S.ball t := by
      show S.rootDist S.root ≤ t
      simp only [Substrate.rootDist, dist_self]; exact ht.1.le
    have h := cut_info_bound_nn S Pr κ hκ hlegal hL.measurableTranscripts est hest (Qset D) (S.ball t) hW
      (D / 2 / 16) (2 / 3) (by norm_num) hrec (8 ^ (D / 2 / 16) * (8 / 7) ^ Fintype.card {u // u ∈ Qset D ∧ S.ι u ∉ S.ball t})
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      (fun c => ball_card c _)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have hk := k_bound S (S.ball t)
    have htb := terminals_in_ball S t ht.1.le
    have hrad := ball_radius_bound p hp q t hq1 ht.1.le ht.2
    have hlog := logb_bound (D / 2 / 16) (Fintype.card {u // u ∈ Qset D ∧ S.ι u ∉ S.ball t})
    rw [← hqdef] at hk
    linarith
  have hBM : ∀ σ : Term D → Bool, ∫⁻ t in Set.Ici (0 : ℝ),
      Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) ≤ Pr.BM (Measure.pi fun u => κ u (σ u)) := by
    intro σ
    have := (lemma_4_2 p).2 S Pr (Measure.pi fun u => κ u (σ u))
    rw [this.1]; exact this.2
  have hmeas : ∀ σ : Term D → Bool,
      Measurable fun t : ℝ => Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) :=
    fun σ => cutTraffic_ball_meas S Pr _
  have hmeasG : Measurable fun t : ℝ =>
      N * ∑ σ : Term D → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) :=
    measurable_const.mul (Finset.measurable_sum _ fun σ _ => hmeas σ)
  calc ENNReal.ofReal (1 / 100 * q ^ (1 + 1 / (p : ℝ)))
      ≤ ENNReal.ofReal (q / 10 * t0) := ENNReal.ofReal_le_ofReal (final_arith p hp q hqpos)
    _ = ENNReal.ofReal (q / 10) * volume (Set.Ioc (0 : ℝ) t0) := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ _ in Set.Ioc (0 : ℝ) t0, ENNReal.ofReal (q / 10) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) t0,
          N * ∑ σ : Term D → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) :=
        setLIntegral_mono hmeasG hcut
    _ ≤ ∫⁻ t in Set.Ici (0 : ℝ),
          N * ∑ σ : Term D → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) :=
        lintegral_mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)
    _ = N * ∑ σ : Term D → Bool, ∫⁻ t in Set.Ici (0 : ℝ),
          Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) (S.ball t) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ => hmeas σ),
          lintegral_finsetSum _ fun σ _ => hmeas σ]
    _ ≤ N * ∑ σ : Term D → Bool, Pr.BM (Measure.pi fun u => κ u (σ u)) :=
        by gcongr with σ; exact hBM σ

lemma avg_le_sup {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) (M : ℝ≥0∞) (h : ∀ a, f a ≤ M) :
    ((Fintype.card α : ℝ≥0∞))⁻¹ * ∑ a, f a ≤ M := by
  have hc : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  calc ((Fintype.card α : ℝ≥0∞))⁻¹ * ∑ a, f a ≤ ((Fintype.card α : ℝ≥0∞))⁻¹ * ∑ _a : α, M :=
        by gcongr with a; exact h a
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hc (by simp), one_mul]

end ILBAux

open SpatialHalfspace.FullLabels ILBAux in
theorem solution (p : ℕ) (hp : 1 ≤ p) (D : ℕ)
    (hq1 : (2 : ℝ) ^ (p + 1) ≤ ((D / 2 : ℕ) : ℝ)) (hq2 : (30 : ℝ) ≤ ((D / 2 : ℕ) : ℝ))
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ epsStar) (δ : ℝ) (hδ : δ ≤ 1 / 3)
    (S : Substrate p (Term D)) :
    (∀ Pr : Protocol S (SampleInp D) (Vec D → Bool), Pr.IsLearner false →
      Pr.Achieves sampleModel (env (muD D)) ε (1 - δ) →
      ENNReal.ofReal (1 / 100 * ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
        Pr.worstBM sampleModel (env (muD D))) ∧
    (∀ Pr : Protocol S (KernelInp D) (Vec D → Bool), Pr.IsLearner false →
      Pr.Achieves kernelModel (env (muD D)) ε (1 - δ) →
      ENNReal.ofReal (1 / 100 * ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
        Pr.worstBM kernelModel (env (muD D))) := by
  have h23 : ENNReal.ofReal (2 / 3) ≤ ENNReal.ofReal (1 - δ) := ENNReal.ofReal_le_ofReal (by linarith)
  constructor
  · intro Pr hL hA
    refine le_trans (core hp hq1 hq2 ε hε S Pr κS (fun u b => inferInstance) hL ?_ ?_) ?_
    · intro σ; rw [← sample_law]; exact hA.legal _ (PT_mem_env _)
    · intro σ; rw [← sample_law]; exact h23.trans (hA.success _ (PT_mem_env _))
    · refine avg_le_sup _ _ fun σ => ?_
      rw [← sample_law]
      exact le_iSup₂ (f := fun Pt (_ : Pt ∈ env (muD D)) => Pr.BM (sampleModel Pt)) _ (PT_mem_env _)
  · intro Pr hL hA
    refine le_trans (core hp hq1 hq2 ε hε S Pr κK (fun u b => inferInstance) hL ?_ ?_) ?_
    · intro σ; rw [← kernel_law]; exact hA.legal _ (PT_mem_env _)
    · intro σ; rw [← kernel_law]; exact h23.trans (hA.success _ (PT_mem_env _))
    · refine avg_le_sup _ _ fun σ => ?_
      rw [← kernel_law]
      exact le_iSup₂ (f := fun Pt (_ : Pt ∈ env (muD D)) => Pr.BM (kernelModel Pt)) _ (PT_mem_env _)
