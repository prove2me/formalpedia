-- Prove2me | solution 1 for VSPSqrt.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:42:32.93999+00:00
-- url     : https://prove2.me/submissions/beaefd73-fae3-43cd-9f31-1ee037e3059f

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VSPSqrt.Lemma62Aux

/-! ## Part 1. Products of densities and the Gaussian shift -/

lemma pi_eq_withDensity {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ν i = (μ i).withDensity (f i)) :
    Measure.pi ν = (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hν : ∀ i, ν i (s i) = ∫⁻ y, (s i).indicator (f i) y ∂(μ i) := by
    intro i; rw [h i, withDensity_apply _ (hs i), lintegral_indicator (hs i)]
  simp_rw [hν]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : (j : ι) → X j) => (s i).indicator (f i) (x i))
    (iIndepFun_pi (X := fun i => (s i).indicator (f i))
      (fun i => ((hf i).indicator (hs i)).aemeasurable))
    (fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (measurePreserving_eval μ i).lintegral_comp ((hf i).indicator (hs i))

/-- The density of `N(m, σ)` with respect to `N(0, σ)`. -/
noncomputable def rdens (σ : ℝ≥0) (m t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (m * t / σ - m ^ 2 / (2 * σ)))

lemma measurable_rdens (σ : ℝ≥0) (m : ℝ) : Measurable (rdens σ m) := by
  unfold rdens; fun_prop

lemma gaussianReal_eq_withDensity {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ℝ) :
    gaussianReal m σ = (gaussianReal 0 σ).withDensity (rdens σ m) := by
  rw [gaussianReal_of_var_ne_zero _ hσ, gaussianReal_of_var_ne_zero _ hσ]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
      (measurable_rdens _ _) hs]
  refine setLIntegral_congr_fun hs (fun t _ => ?_)
  simp only [Pi.mul_apply, gaussianPDF, rdens]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  simp only [mul_assoc, ← Real.exp_add]
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  congr 2
  field_simp
  ring

section Prior

variable {ι : Type} [Fintype ι] (n : ι → ℕ)

/-- Parameter space: one vector of coordinates per slot. -/
abbrev Th := (a : ι) → Fin (n a) → ℝ

/-- The prior: independent centered Gaussians of variance `σ` in every coordinate. -/
noncomputable def prior (σ : ℝ≥0) : Measure (Th n) :=
  Measure.pi fun a => Measure.pi fun _ : Fin (n a) => gaussianReal 0 σ

instance (σ : ℝ≥0) : IsProbabilityMeasure (prior n σ) := by
  unfold prior; infer_instance

/-- Density of the shifted prior with respect to the prior. -/
noncomputable def dens (σ : ℝ≥0) (s θ : Th n) : ℝ≥0∞ :=
  ∏ a, ∏ j, rdens σ (s a j) (θ a j)

lemma measurable_dens (σ : ℝ≥0) (s : Th n) : Measurable (dens n σ s) := by
  unfold dens
  refine Finset.measurable_prod _ (fun a _ => Finset.measurable_prod _ (fun j _ => ?_))
  exact (measurable_rdens σ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply a))

lemma dens_eq (σ : ℝ≥0) (s θ : Th n) :
    dens n σ s θ = ENNReal.ofReal (Real.exp ((∑ a, ∑ j, s a j * θ a j) / σ -
      (∑ a, ∑ j, s a j ^ 2) / (2 * σ))) := by
  unfold dens rdens
  have : (∑ a, ∑ j, s a j * θ a j) / (σ : ℝ) - (∑ a, ∑ j, s a j ^ 2) / (2 * σ) =
      ∑ a, ∑ j, (s a j * θ a j / σ - s a j ^ 2 / (2 * σ)) := by
    simp only [Finset.sum_div, Finset.sum_sub_distrib]
  rw [this, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

lemma prior_map_shift {σ : ℝ≥0} (hσ : σ ≠ 0) (s : Th n) :
    (prior n σ).map (fun θ => s + θ) = (prior n σ).withDensity (dens n σ s) := by
  -- the shifted prior is the product of shifted Gaussians
  have hin : ∀ a, (Measure.pi fun _ : Fin (n a) => gaussianReal 0 σ).map
      (fun y j => s a j + y j) = Measure.pi fun j => gaussianReal (s a j) σ := by
    intro a
    have : ∀ j : Fin (n a), SigmaFinite ((gaussianReal 0 σ).map (fun t => s a j + t)) := by
      intro j; rw [gaussianReal_map_const_add]; infer_instance
    rw [Measure.pi_map_pi (f := fun j (t : ℝ) => s a j + t) (fun j => by fun_prop)]
    congr 1; ext1 j
    rw [gaussianReal_map_const_add, zero_add]
  have h1 : (prior n σ).map (fun θ => s + θ) =
      Measure.pi fun a => Measure.pi fun j : Fin (n a) => gaussianReal (s a j) σ := by
    have : ∀ a, SigmaFinite ((Measure.pi fun _ : Fin (n a) => gaussianReal 0 σ).map
        (fun y j => s a j + y j)) := by
      intro a; rw [hin a]; infer_instance
    have key := Measure.pi_map_pi (μ := fun a => Measure.pi fun _ : Fin (n a) => gaussianReal 0 σ)
      (f := fun a (y : Fin (n a) → ℝ) j => s a j + y j)
      (fun a => (measurable_pi_lambda _
        (fun j => measurable_const.add (measurable_pi_apply j))).aemeasurable)
    refine (Eq.trans ?_ key).trans ?_
    · rfl
    · congr 1; ext1 a; exact hin a
  rw [h1]
  have hin2 : ∀ a, (Measure.pi fun j : Fin (n a) => gaussianReal (s a j) σ) =
      (Measure.pi fun _ : Fin (n a) => gaussianReal 0 σ).withDensity
        (fun y => ∏ j, rdens σ (s a j) (y j)) := by
    intro a
    exact pi_eq_withDensity _ _ _ (fun j => measurable_rdens σ _)
      (fun j => gaussianReal_eq_withDensity hσ _)
  have key := pi_eq_withDensity (fun a => Measure.pi fun _ : Fin (n a) => gaussianReal 0 σ)
    (fun a => Measure.pi fun j : Fin (n a) => gaussianReal (s a j) σ)
    (fun a (y : Fin (n a) → ℝ) => ∏ j, rdens σ (s a j) (y j))
    (fun a => Finset.measurable_prod _
      (fun j _ => (measurable_rdens σ _).comp (measurable_pi_apply j))) hin2
  exact key

/-- The Cameron–Martin shift formula for the prior. -/
lemma lintegral_shift {σ : ℝ≥0} (hσ : σ ≠ 0) (s : Th n) {h : Th n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ θ, h (s + θ) ∂(prior n σ) = ∫⁻ θ, dens n σ s θ * h θ ∂(prior n σ) := by
  rw [← lintegral_map hh (by fun_prop), prior_map_shift n hσ s,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_dens n σ s) hh]
  rfl

end Prior


/-! ## Part 2. All moments, and Gaussian moment computations -/

section AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All finite moments. -/
def AllLp (P : Measure Ω) (f : Ω → ℝ) : Prop := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P

lemma holder_two (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma AllLp.mul {f g : Ω → ℝ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x * g x) := by
  intro p hp
  have h2 : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have := holder_two p
  exact (hg (2 * p) h2).mul' (hf (2 * p) h2)

lemma AllLp.add {f g : Ω → ℝ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

lemma AllLp.sub {f g : Ω → ℝ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x - g x) := fun p hp => (hf p hp).sub (hg p hp)

lemma AllLp.const_mul {f : Ω → ℝ} (hf : AllLp P f) (c : ℝ) :
    AllLp P (fun x => c * f x) := fun p hp => (hf p hp).const_mul c

lemma AllLp.const [IsFiniteMeasure P] (c : ℝ) : AllLp P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma AllLp.prod [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (P := P) 1
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AllLp.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∑ i ∈ s, f i x) := by
  intro p hp
  exact memLp_finsetSum s (fun i hi => hf i hi p hp)

lemma AllLp.integrable {f : Ω → ℝ} (hf : AllLp P f) : Integrable f P :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

lemma AllLp.aesm {f : Ω → ℝ} (hf : AllLp P f) : AEStronglyMeasurable f P :=
  (hf 1 ENNReal.one_ne_top).aestronglyMeasurable

end AllLp

lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) : ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq] at hf ⊢
  rw [integral_map hφ.measurable.aemeasurable hf]

section OneSlot

variable (σ : ℝ≥0) {m : ℕ}

/-- The law of one slot of the prior. -/
noncomputable abbrev slotPrior (σ : ℝ≥0) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => gaussianReal 0 σ

lemma allLp_slot (i : Fin m) : AllLp (slotPrior σ m) (fun y => y i) :=
  fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving (measurePreserving_eval _ i)

lemma integral_slot_coord (i : Fin m) : ∫ y, y i ∂(slotPrior σ m) = 0 := by
  rw [integral_comp_mp (φ := fun y : Fin m → ℝ => y i) (f := fun t : ℝ => t)
    (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 σ) i) aestronglyMeasurable_id]
  simp

lemma integral_slot_lin (c : ℝ) (i : Fin m) : ∫ y, (c + y i) ∂(slotPrior σ m) = c := by
  rw [integral_add (integrable_const c) (allLp_slot σ i).integrable, integral_slot_coord]
  simp

lemma integral_slot_mul (i i' : Fin m) :
    ∫ y, y i * y i' ∂(slotPrior σ m) = if i = i' then (σ : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [integral_comp_mp (φ := fun y : Fin m → ℝ => y i) (f := fun t : ℝ => t * t)
      (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 σ) i)
      (by fun_prop)]
    have := variance_of_integral_eq_zero (X := fun t : ℝ => t) (μ := gaussianReal 0 σ)
      aemeasurable_id' (by simp)
    rw [variance_fun_id_gaussianReal] at this
    rw [this]
    congr 1; ext t; ring
  · have hind : IndepFun (fun y : Fin m → ℝ => y i) (fun y => y i') (slotPrior σ m) :=
      (iIndepFun_pi (X := fun _ : Fin m => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (allLp_slot σ i).aesm (allLp_slot σ i').aesm,
      integral_slot_coord]
    simp

lemma integral_slot_quad (c c' : ℝ) (i i' : Fin m) :
    ∫ y, (c + y i) * (c' + y i') ∂(slotPrior σ m) = c * c' + if i = i' then (σ : ℝ) else 0 := by
  have hi := allLp_slot σ i
  have hi' := allLp_slot σ i'
  have e : (fun y : Fin m → ℝ => (c + y i) * (c' + y i')) =
      fun y => c * c' + ((c * y i' + c' * y i) + y i * y i') := by
    ext y; ring
  rw [e, integral_add (integrable_const _) (((hi'.const_mul c).add (hi.const_mul c')).add
      (hi.mul hi')).integrable,
    integral_add ((hi'.const_mul c).add (hi.const_mul c')).integrable (hi.mul hi').integrable,
    integral_add (hi'.const_mul c).integrable (hi.const_mul c').integrable,
    integral_const, integral_const_mul, integral_const_mul, integral_slot_coord,
    integral_slot_coord, integral_slot_mul]
  simp

end OneSlot

section PriorMoments

variable {ι : Type} [Fintype ι] (n : ι → ℕ) (σ : ℝ≥0)

lemma mp_slot (a : ι) : MeasurePreserving (fun θ : Th n => θ a) (prior n σ) (slotPrior σ (n a)) :=
  measurePreserving_eval _ a

lemma allLp_coord (a : ι) (j : Fin (n a)) : AllLp (prior n σ) (fun θ => θ a j) :=
  fun p hp => (allLp_slot σ j p hp).comp_measurePreserving (mp_slot n σ a)

lemma integral_coord (a : ι) (j : Fin (n a)) : ∫ θ, θ a j ∂(prior n σ) = 0 := by
  rw [integral_comp_mp (f := fun y : Fin (n a) → ℝ => y j) (mp_slot n σ a)
    (allLp_slot σ j).aesm, integral_slot_coord]

lemma integral_prod_subset (T : Finset ι) (g : ∀ a, (Fin (n a) → ℝ) → ℝ) :
    ∫ θ, ∏ a ∈ T, g a (θ a) ∂(prior n σ) = ∏ a ∈ T, ∫ y, g a y ∂(slotPrior σ (n a)) := by
  classical
  calc ∫ θ, ∏ a ∈ T, g a (θ a) ∂(prior n σ)
      = ∫ θ, ∏ a, (fun a y => if a ∈ T then g a y else 1) a (θ a) ∂(prior n σ) := by
        congr 1; ext θ
        rw [← Fintype.prod_ite_mem T]
    _ = ∏ a, ∫ y, (fun a y => if a ∈ T then g a y else 1) a y ∂(slotPrior σ (n a)) := by
        unfold prior
        exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun a y => if a ∈ T then g a y else 1)
    _ = ∏ a ∈ T, ∫ y, g a y ∂(slotPrior σ (n a)) := by
        rw [← Fintype.prod_ite_mem T]
        refine Finset.prod_congr rfl (fun a _ => ?_)
        by_cases h : a ∈ T
        · simp only [h, if_true]
        · simp [h]

lemma integral_prod_lin (s : Th n) (T : Finset ι) (i : ∀ a, Fin (n a)) :
    ∫ θ, ∏ a ∈ T, (s a (i a) + θ a (i a)) ∂(prior n σ) = ∏ a ∈ T, s a (i a) := by
  rw [integral_prod_subset n σ T (fun a y => s a (i a) + y (i a))]
  exact Finset.prod_congr rfl (fun a _ => integral_slot_lin σ _ _)

lemma integral_prod_quad (s : Th n) (T : Finset ι) (i i' : ∀ a, Fin (n a)) :
    ∫ θ, ∏ a ∈ T, ((s a (i a) + θ a (i a)) * (s a (i' a) + θ a (i' a))) ∂(prior n σ) =
      ∏ a ∈ T, (s a (i a) * s a (i' a) + if i a = i' a then (σ : ℝ) else 0) := by
  rw [integral_prod_subset n σ T (fun a y => (s a (i a) + y (i a)) * (s a (i' a) + y (i' a)))]
  exact Finset.prod_congr rfl (fun a _ => integral_slot_quad σ _ _ _ _)

end PriorMoments


/-! ## Part 3. Jensen for the exponential -/

lemma jensen_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → ℝ} (hH : Integrable H P) :
    ENNReal.ofReal (Real.exp (∫ x, H x ∂P)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (H x)) ∂P := by
  set c := ∫ x, H x ∂P with hc
  have h0 : Integrable (fun x => 1 + H x) P := (integrable_const 1).add hH
  have h1 : Integrable (fun x => 1 + H x - c) P := h0.sub (integrable_const c)
  have hf : Integrable (fun x => Real.exp c * (1 + H x - c)) P := h1.const_mul _
  have hint : ∫ x, Real.exp c * (1 + H x - c) ∂P = Real.exp c := by
    rw [integral_const_mul, integral_sub h0 (integrable_const c),
      integral_add (integrable_const 1) hH]
    simp [← hc]
  have hf' : Integrable (fun x => max (Real.exp c * (1 + H x - c)) 0) P :=
    hf.sup (integrable_const 0)
  calc ENNReal.ofReal (Real.exp c) = ENNReal.ofReal (∫ x, Real.exp c * (1 + H x - c) ∂P) := by
        rw [hint]
    _ ≤ ENNReal.ofReal (∫ x, max (Real.exp c * (1 + H x - c)) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf' (fun x => le_max_left _ _))
    _ = ∫⁻ x, ENNReal.ofReal (max (Real.exp c * (1 + H x - c)) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hf' (ae_of_all _ (fun x => le_max_right _ _))
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (H x)) ∂P := by
        refine lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (max_le ?_ (Real.exp_pos _).le))
        have h2 := Real.add_one_le_exp (H x - c)
        have h3 : Real.exp (H x) = Real.exp c * Real.exp (H x - c) := by
          rw [← Real.exp_add]; ring_nf
        rw [h3]
        have := Real.exp_pos c
        nlinarith

/-! ## Part 4. The tensor-specific functions -/

/-- Expansion of a sum of squares of fibre sums. -/
lemma sq_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → ℝ) (r : α → β) :
    ∑ k, (∑ i ∈ Finset.univ.filter (fun i => r i = k), f i) ^ 2 =
      ∑ i, ∑ i', if r i = r i' then f i * f i' else 0 := by
  have : ∀ k, (∑ i ∈ Finset.univ.filter (fun i => r i = k), f i) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i => r i = k), ∑ i', if r i = r i' then f i * f i' else 0 := by
    intro k
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i'; simp [hi.2, eq_comm]
  simp_rw [this]
  exact Finset.sum_fiberwise _ _ _

variable {b : ℕ} {N : Fin (b + 1) → ℕ}

/-- The slots `1, …, b`. -/
def TT (b : ℕ) : Finset (Fin (b + 1)) := Finset.univ.erase 0

lemma card_TT (b : ℕ) : (TT b).card = b := by
  simp [TT, Finset.card_erase_of_mem]

/-- `u(θ) = D(·, θ_1, …, θ_b) ∈ ℝ^{N_0}`. -/
def uvec (D : Tensor ℝ (b + 1) N) (θ : Th N) (j : Fin (N 0)) : ℝ :=
  ∑ idx ∈ Finset.univ.filter (fun idx : ((a : Fin (b + 1)) → Fin (N a)) => idx 0 = j),
    D idx * ∏ a ∈ TT b, θ a (idx a)

/-- `v(θ) = |u(θ)|²`. -/
def vfun (D : Tensor ℝ (b + 1) N) (θ : Th N) : ℝ := ∑ j, uvec D θ j ^ 2

/-- The exponent `λ D(g, θ) - λ² v(θ) / 2`. -/
noncomputable def Ffun (D : Tensor ℝ (b + 1) N) (lam : ℝ) (g : Fin (N 0) → ℝ) (θ : Th N) : ℝ :=
  lam * ∑ j, g j * uvec D θ j - lam ^ 2 / 2 * vfun D θ

/-- `W_λ(g) = 𝔼_π exp(λ D(g, θ) - λ² v(θ) / 2)`. -/
noncomputable def Wf (D : Tensor ℝ (b + 1) N) (σ : ℝ≥0) (lam : ℝ) (g : Fin (N 0) → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (Real.exp (Ffun D lam g θ)) ∂(prior N σ)

variable (D : Tensor ℝ (b + 1) N)

lemma continuous_uvec (j : Fin (N 0)) : Continuous (fun θ : Th N => uvec D θ j) := by
  unfold uvec
  refine continuous_finsetSum _ (fun idx _ => continuous_const.mul
    (continuous_finsetProd _ (fun a _ => ?_)))
  exact (continuous_apply _).comp (continuous_apply a)

lemma continuous_Ffun (lam : ℝ) :
    Continuous (fun p : (Fin (N 0) → ℝ) × Th N => Ffun D lam p.1 p.2) := by
  unfold Ffun vfun
  have hu : ∀ j, Continuous (fun p : (Fin (N 0) → ℝ) × Th N => uvec D p.2 j) :=
    fun j => (continuous_uvec D j).comp continuous_snd
  refine (continuous_const.mul (continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).comp continuous_fst).mul (hu j)))).sub
    (continuous_const.mul (continuous_finsetSum _ (fun j _ => (hu j).pow 2)))

lemma vfun_eq (θ : Th N) : vfun D θ = ∑ idx, ∑ idx',
    if idx 0 = idx' 0 then (D idx * ∏ a ∈ TT b, θ a (idx a)) *
      (D idx' * ∏ a ∈ TT b, θ a (idx' a)) else 0 := by
  unfold vfun uvec
  exact sq_fiber _ _

variable (σ : ℝ≥0)

lemma allLp_lin (s : Th N) (idx : (a : Fin (b + 1)) → Fin (N a)) :
    AllLp (prior N σ) (fun θ => ∏ a ∈ TT b, (s + θ) a (idx a)) :=
  AllLp.prod _ (fun a _ => (AllLp.const _).add (allLp_coord N σ a (idx a)))

lemma allLp_uvec (s : Th N) (j : Fin (N 0)) :
    AllLp (prior N σ) (fun θ => uvec D (s + θ) j) :=
  AllLp.sum _ (fun idx _ => (allLp_lin σ s idx).const_mul _)

lemma allLp_vfun (s : Th N) : AllLp (prior N σ) (fun θ => vfun D (s + θ)) :=
  AllLp.sum _ (fun j _ => by
    simpa [sq] using (allLp_uvec D σ s j).mul (allLp_uvec D σ s j))

lemma integral_uvec (s : Th N) (j : Fin (N 0)) :
    ∫ θ, uvec D (s + θ) j ∂(prior N σ) = uvec D s j := by
  unfold uvec
  rw [integral_finsetSum _ (fun idx _ => ((allLp_lin σ s idx).const_mul _).integrable)]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  rw [integral_const_mul]
  congr 1
  simp only [Pi.add_apply]
  exact integral_prod_lin N σ s (TT b) idx

lemma integral_vfun (s : Th N) :
    ∫ θ, vfun D (s + θ) ∂(prior N σ) = ∑ idx, ∑ idx',
      if idx 0 = idx' 0 then D idx * D idx' * ∏ a ∈ TT b,
        (s a (idx a) * s a (idx' a) + if idx a = idx' a then (σ : ℝ) else 0) else 0 := by
  have e : ∀ θ : Th N, vfun D (s + θ) = ∑ idx, ∑ idx',
      (if idx 0 = idx' 0 then D idx * D idx' else 0) *
        ∏ a ∈ TT b, ((s a (idx a) + θ a (idx a)) * (s a (idx' a) + θ a (idx' a))) := by
    intro θ
    rw [vfun_eq]
    refine Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun idx' _ => ?_))
    rw [Finset.prod_mul_distrib]
    simp only [Pi.add_apply]
    split_ifs <;> ring
  simp_rw [e]
  have hq : ∀ idx idx' : ((a : Fin (b + 1)) → Fin (N a)), AllLp (prior N σ) (fun θ =>
      ∏ a ∈ TT b, ((s a (idx a) + θ a (idx a)) * (s a (idx' a) + θ a (idx' a)))) :=
    fun idx idx' => AllLp.prod _ (fun a _ => ((AllLp.const _).add (allLp_coord N σ a _)).mul
      ((AllLp.const _).add (allLp_coord N σ a _)))
  rw [integral_finsetSum _ (fun idx _ => (AllLp.sum _ (fun idx' _ =>
    (hq idx idx').const_mul _)).integrable)]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  rw [integral_finsetSum _ (fun idx' _ => ((hq idx idx').const_mul _).integrable)]
  refine Finset.sum_congr rfl (fun idx' _ => ?_)
  rw [integral_const_mul, integral_prod_quad N σ s (TT b) idx idx']
  split_ifs <;> ring


/-! ## Part 5. Partition norms and the bound on `𝔼 v` -/

/-- Restriction of a multi-index to the slots outside `I`. -/
def res (I : Finset (Fin (b + 1))) (idx : (a : Fin (b + 1)) → Fin (N a)) :
    (a : ↥(Finset.univ \ I)) → Fin (N a) := fun a => idx a

lemma res_eq_iff (I : Finset (Fin (b + 1))) (idx idx' : (a : Fin (b + 1)) → Fin (N a)) :
    res I idx = res I idx' ↔ ∀ a ∉ I, idx a = idx' a := by
  constructor
  · intro h a ha
    exact congrFun h ⟨a, by simp [ha]⟩
  · intro h; funext a
    exact h a (Finset.mem_sdiff.1 a.2).2

lemma partNorm_bdd (J : Finset (Finset (Fin (b + 1)))) :
    BddAbove {t : ℝ | ∃ y : (g : Finset (Fin (b + 1))) → ((a : g) → Fin (N a)) → ℝ,
      (∀ g ∈ J, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
        t = ‖∑ idx, D idx * ∏ g ∈ J, y g (fun a => idx a)‖} := by
  refine ⟨∑ idx, |D idx|, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  calc ‖∑ idx, D idx * ∏ g ∈ J, y g (fun a => idx a)‖
      ≤ ∑ idx, ‖D idx * ∏ g ∈ J, y g (fun a => idx a)‖ := norm_sum_le _ _
    _ ≤ ∑ idx, |D idx| := by
      refine Finset.sum_le_sum (fun idx _ => ?_)
      rw [norm_mul, norm_prod, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun g hg => ?_))
      have h1 := hy g hg
      have h2 : ‖y g (fun a => idx a)‖ ^ 2 ≤ 1 := le_trans (Finset.single_le_sum
        (f := fun i => ‖y g i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)) h1
      nlinarith [norm_nonneg (y g (fun a => idx a))]

lemma sumsq_le_partNorm (I : Finset (Fin (b + 1))) (x : Th N)
    (hx : ∀ a ∈ I, ∑ j, x a j ^ 2 ≤ 1) :
    ∑ k, (∑ idx ∈ Finset.univ.filter (fun idx => res I idx = k),
      D idx * ∏ a ∈ I, x a (idx a)) ^ 2 ≤ partNorm D (slotBlocks I) ^ 2 := by
  classical
  set w : (g : Finset (Fin (b + 1))) → ((a : ↥g) → Fin (N a)) → ℝ := fun g k =>
    ∑ idx ∈ Finset.univ.filter (fun idx : ((a : Fin (b + 1)) → Fin (N a)) =>
      (fun a : ↥g => idx a) = k), D idx * ∏ a ∈ I, x a (idx a) with hw
  set S := ∑ k, (w (Finset.univ \ I) k) ^ 2 with hSdef
  change S ≤ _
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun k _ => sq_nonneg (w (Finset.univ \ I) k)) :
    0 ≤ S) with hS | hS
  · rw [hSdef.trans hS.symm]; exact sq_nonneg _
  set nn := Real.sqrt S with hnndef
  have hn : 0 < nn := Real.sqrt_pos.2 hS
  have hnn : nn ^ 2 = S := Real.sq_sqrt hS.le
  let y : (g : Finset (Fin (b + 1))) → ((a : g) → Fin (N a)) → ℝ := fun g k =>
    if g = Finset.univ \ I then w g k / nn else ∏ a : ↥g, x a (k a)
  have hnot : ∀ i ∈ I, ({i} : Finset (Fin (b + 1))) ≠ Finset.univ \ I := by
    intro i hi h
    have : i ∈ Finset.univ \ I := h ▸ Finset.mem_singleton_self i
    simp [hi] at this
  have hy : ∀ g ∈ slotBlocks I, ∑ k, ‖y g k‖ ^ 2 ≤ 1 := by
    intro g hg
    by_cases hgI : g = Finset.univ \ I
    · subst hgI
      simp only [y, if_true, Real.norm_eq_abs, sq_abs, div_pow]
      rw [← Finset.sum_div, hnn, div_self hS.ne']
    · simp only [y, if_neg hgI, Real.norm_eq_abs, sq_abs]
      have hg' : ∀ a ∈ g, a ∈ I := by
        unfold slotBlocks at hg
        rw [Finset.mem_insert] at hg
        rcases hg with h | h
        · exact absurd h hgI
        rw [Finset.mem_image] at h
        obtain ⟨i, hi, rfl⟩ := h
        intro a ha
        rw [Finset.mem_singleton] at ha
        rw [ha]; exact hi
      calc ∑ k : ((a : ↥g) → Fin (N a)), (∏ a : ↥g, x a (k a)) ^ 2
          = ∏ a : ↥g, ∑ j, x a j ^ 2 := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.prod_pow]
        _ ≤ 1 := Finset.prod_le_one (fun a _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            (fun a _ => hx a (hg' a a.2))
  have hnotmem : Finset.univ \ I ∉ I.image (fun i => ({i} : Finset (Fin (b + 1)))) := by
    intro h
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 h
    exact hnot i hi hi'
  have hprod : ∀ idx : ((a : Fin (b + 1)) → Fin (N a)),
      ∏ g ∈ slotBlocks I, y g (fun a => idx a) =
        w (Finset.univ \ I) (res I idx) / nn * ∏ a ∈ I, x a (idx a) := by
    intro idx
    unfold slotBlocks
    rw [Finset.prod_insert hnotmem, Finset.prod_image
      (fun i _ j _ h => Finset.singleton_inj.1 h)]
    congr 1
    · simp only [y, if_true]; rfl
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      simp only [y, if_neg (hnot i hi)]
      rw [Finset.prod_coe_sort {i} (fun a => x a (idx a)), Finset.prod_singleton]
  have hval : ∑ idx, D idx * ∏ g ∈ slotBlocks I, y g (fun a => idx a) = nn := by
    simp_rw [hprod]
    have e1 : ∑ idx, D idx * (w (Finset.univ \ I) (res I idx) / nn * ∏ a ∈ I, x a (idx a)) =
        (∑ idx, (D idx * ∏ a ∈ I, x a (idx a)) * w (Finset.univ \ I) (res I idx)) / nn := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      ring
    have e2 : ∑ idx, (D idx * ∏ a ∈ I, x a (idx a)) * w (Finset.univ \ I) (res I idx) = S := by
      rw [← Finset.sum_fiberwise Finset.univ (res I)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [sq]
      change _ = (∑ idx ∈ Finset.univ.filter (fun idx => res I idx = k),
        D idx * ∏ a ∈ I, x a (idx a)) * w (Finset.univ \ I) k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun idx hidx => ?_)
      rw [(Finset.mem_filter.1 hidx).2]
    rw [e1, e2, ← hnn, sq, mul_self_div_self]
  have hle : nn ≤ partNorm D (slotBlocks I) := by
    unfold partNorm
    apply le_csSup (partNorm_bdd D _)
    exact ⟨y, hy, by rw [hval, Real.norm_eq_abs, abs_of_pos hn]⟩
  rw [← hnn]
  exact pow_le_pow_left₀ hn.le hle 2

variable (σ : ℝ≥0)

/-- `V = ∑_I σ^{b-|I|} ‖D‖²_{Q_I}`. -/
noncomputable def Vσ : ℝ :=
  ∑ I ∈ (TT b).powerset, (σ : ℝ) ^ ((TT b) \ I).card * partNorm D (slotBlocks I) ^ 2

lemma vbound (s : Th N) (hs : ∀ a ∈ TT b, ∑ j, s a j ^ 2 ≤ 1) :
    ∑ idx, ∑ idx', (if idx 0 = idx' 0 then D idx * D idx' * ∏ a ∈ TT b,
      (s a (idx a) * s a (idx' a) + if idx a = idx' a then (σ : ℝ) else 0) else 0) ≤
      Vσ D σ := by
  classical
  set f : Finset (Fin (b + 1)) → ((a : Fin (b + 1)) → Fin (N a)) → ℝ :=
    fun I idx => D idx * ∏ a ∈ I, s a (idx a) with hf
  have hterm : ∀ idx idx' : ((a : Fin (b + 1)) → Fin (N a)),
      (if idx 0 = idx' 0 then D idx * D idx' * ∏ a ∈ TT b,
        (s a (idx a) * s a (idx' a) + if idx a = idx' a then (σ : ℝ) else 0) else 0) =
      ∑ I ∈ (TT b).powerset, (σ : ℝ) ^ ((TT b) \ I).card *
        (if res I idx = res I idx' then f I idx * f I idx' else 0) := by
    intro idx idx'
    by_cases h0 : idx 0 = idx' 0
    · rw [if_pos h0, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I hI => ?_)
      rw [Finset.mem_powerset] at hI
      rw [Finset.prod_ite_zero, Finset.prod_const]
      have hiff : res I idx = res I idx' ↔ ∀ a ∈ TT b \ I, idx a = idx' a := by
        rw [res_eq_iff]
        constructor
        · intro h a ha; exact h a (Finset.mem_sdiff.1 ha).2
        · intro h a ha
          by_cases ha0 : a = 0
          · subst ha0; exact h0
          · exact h a (Finset.mem_sdiff.2 ⟨by simp [TT, ha0], ha⟩)
      by_cases hc : ∀ a ∈ TT b \ I, idx a = idx' a
      · rw [if_pos hc, if_pos (hiff.2 hc)]
        simp only [hf]
        rw [Finset.prod_mul_distrib]
        ring
      · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
        ring
    · rw [if_neg h0]
      symm
      refine Finset.sum_eq_zero (fun I hI => ?_)
      have h0I : (0 : Fin (b + 1)) ∉ I := fun h => by
        have := Finset.mem_powerset.1 hI h
        simp [TT] at this
      rw [if_neg (fun h => h0 ((res_eq_iff I idx idx').1 h 0 h0I))]
      ring
  calc ∑ idx, ∑ idx', (if idx 0 = idx' 0 then D idx * D idx' * ∏ a ∈ TT b,
        (s a (idx a) * s a (idx' a) + if idx a = idx' a then (σ : ℝ) else 0) else 0)
      = ∑ idx, ∑ idx', ∑ I ∈ (TT b).powerset, (σ : ℝ) ^ ((TT b) \ I).card *
          (if res I idx = res I idx' then f I idx * f I idx' else 0) :=
        Finset.sum_congr rfl (fun idx _ => Finset.sum_congr rfl (fun idx' _ => hterm idx idx'))
    _ = ∑ I ∈ (TT b).powerset, ∑ idx, ∑ idx', (σ : ℝ) ^ ((TT b) \ I).card *
          (if res I idx = res I idx' then f I idx * f I idx' else 0) := by
        exact (Finset.sum_congr rfl (fun idx _ => Finset.sum_comm)).trans Finset.sum_comm
    _ = ∑ I ∈ (TT b).powerset, (σ : ℝ) ^ ((TT b) \ I).card *
          ∑ k, (∑ idx ∈ Finset.univ.filter (fun idx => res I idx = k), f I idx) ^ 2 := by
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [sq_fiber, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun idx _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ Vσ D σ := by
        refine Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_left ?_ (pow_nonneg σ.2 _))
        exact sumsq_le_partNorm D I s (fun a ha => hs a (Finset.mem_powerset.1 hI ha))


/-! ## Part 6. The Gibbs inequality and `𝔼_g W_λ = 1` -/

lemma gibbs {σ : ℝ≥0} (hσ : σ ≠ 0) (lam : ℝ) (g : Fin (N 0) → ℝ) (s : Th N)
    (hs : ∀ a ∈ TT b, ∑ j, s a j ^ 2 ≤ 1) (hs0 : ∀ j, s 0 j = 0) :
    ENNReal.ofReal (Real.exp (lam * ∑ j, g j * uvec D s j - lam ^ 2 / 2 * Vσ D σ -
      b / (2 * σ))) ≤ Wf D σ lam g := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  set Q : Th N → ℝ := fun θ => ∑ a, ∑ j, s a j * θ a j with hQ
  set K : ℝ := ∑ a, ∑ j, s a j ^ 2 with hK
  set H : Th N → ℝ := fun θ => lam * ∑ j, g j * uvec D (s + θ) j -
    lam ^ 2 / 2 * vfun D (s + θ) - (σ : ℝ)⁻¹ * Q θ - K / (2 * σ) with hH
  have hcont : Continuous (fun θ : Th N => Ffun D lam g θ) :=
    (continuous_Ffun D lam).comp (Continuous.prodMk continuous_const continuous_id)
  have hQc : Continuous Q := continuous_finsetSum _ (fun a _ => continuous_finsetSum _
    (fun j _ => continuous_const.mul ((continuous_apply j).comp (continuous_apply a))))
  set h : Th N → ℝ≥0∞ := fun θ =>
    ENNReal.ofReal (Real.exp (Ffun D lam g θ - Q θ / σ + K / (2 * σ))) with hh
  have hmeas : Measurable h := (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    ((hcont.sub (hQc.div_const _)).add continuous_const))).measurable
  have hW : Wf D σ lam g = ∫⁻ θ, ENNReal.ofReal (Real.exp (H θ)) ∂(prior N σ) := by
    have e1 : Wf D σ lam g = ∫⁻ θ, dens N σ s θ * h θ ∂(prior N σ) := by
      unfold Wf
      refine lintegral_congr (fun θ => ?_)
      rw [dens_eq, hh, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [e1, ← lintegral_shift N hσ s hmeas]
    refine lintegral_congr (fun θ => ?_)
    simp only [hh, hH]
    congr 2
    have : Q (s + θ) = K + Q θ := by
      simp only [hQ, hK, Pi.add_apply, mul_add, Finset.sum_add_distrib, sq]
    rw [this]
    unfold Ffun
    field_simp
    ring
  have hQl : AllLp (prior N σ) Q := AllLp.sum _ (fun a _ => AllLp.sum _
    (fun j _ => (allLp_coord N σ a j).const_mul (s a j)))
  have hA : AllLp (prior N σ) (fun θ => ∑ j, g j * uvec D (s + θ) j) :=
    AllLp.sum _ (fun j _ => (allLp_uvec D σ s j).const_mul (g j))
  have hHl : AllLp (prior N σ) H :=
    (((hA.const_mul lam).sub ((allLp_vfun D σ s).const_mul _)).sub
      (hQl.const_mul _)).sub (AllLp.const _)
  have i1 : ∫ θ, ∑ j, g j * uvec D (s + θ) j ∂(prior N σ) = ∑ j, g j * uvec D s j := by
    rw [integral_finsetSum _ (fun j _ => ((allLp_uvec D σ s j).const_mul (g j)).integrable)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, integral_uvec]
  have i2 : ∫ θ, Q θ ∂(prior N σ) = 0 := by
    simp only [hQ]
    rw [integral_finsetSum _ (fun a _ => (AllLp.sum _ (fun j _ =>
      (allLp_coord N σ a j).const_mul (s a j))).integrable)]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [integral_finsetSum _ (fun j _ => ((allLp_coord N σ a j).const_mul (s a j)).integrable)]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [integral_const_mul, integral_coord, mul_zero]
  have hint : ∫ θ, H θ ∂(prior N σ) = lam * ∑ j, g j * uvec D s j -
      lam ^ 2 / 2 * ∫ θ, vfun D (s + θ) ∂(prior N σ) - K / (2 * σ) := by
    simp only [hH]
    rw [integral_sub (((hA.const_mul lam).sub ((allLp_vfun D σ s).const_mul _)).sub
        (hQl.const_mul _)).integrable (integrable_const _),
      integral_sub ((hA.const_mul lam).sub ((allLp_vfun D σ s).const_mul _)).integrable
        (hQl.const_mul _).integrable,
      integral_sub (hA.const_mul lam).integrable ((allLp_vfun D σ s).const_mul _).integrable,
      integral_const_mul, integral_const_mul, integral_const_mul, i1, i2, integral_const]
    simp
  have hKb : K ≤ b := by
    have h0 : ∑ j, s 0 j ^ 2 = 0 := Finset.sum_eq_zero (fun j _ => by rw [hs0 j]; ring)
    rw [hK, ← Finset.sum_erase (f := fun a => ∑ j, s a j ^ 2) (a := 0) Finset.univ h0]
    calc ∑ a ∈ Finset.univ.erase 0, ∑ j, s a j ^ 2 ≤ ∑ a ∈ TT b, (1 : ℝ) :=
          Finset.sum_le_sum (fun a ha => hs a ha)
      _ = b := by simp [card_TT]
  have hV : ∫ θ, vfun D (s + θ) ∂(prior N σ) ≤ Vσ D σ := by
    rw [integral_vfun]; exact vbound D σ s hs
  have hfinal : lam * ∑ j, g j * uvec D s j - lam ^ 2 / 2 * Vσ D σ - b / (2 * σ) ≤
      ∫ θ, H θ ∂(prior N σ) := by
    rw [hint]
    have h1 : lam ^ 2 / 2 * ∫ θ, vfun D (s + θ) ∂(prior N σ) ≤ lam ^ 2 / 2 * Vσ D σ :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have h2 : K / (2 * σ) ≤ b / (2 * σ) := div_le_div_of_nonneg_right hKb (by positivity)
    linarith
  calc ENNReal.ofReal (Real.exp (lam * ∑ j, g j * uvec D s j - lam ^ 2 / 2 * Vσ D σ -
        b / (2 * σ))) ≤ ENNReal.ofReal (Real.exp (∫ θ, H θ ∂(prior N σ))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hfinal)
    _ ≤ ∫⁻ θ, ENNReal.ofReal (Real.exp (H θ)) ∂(prior N σ) := jensen_exp hHl.integrable
    _ = Wf D σ lam g := hW.symm

lemma lintegral_exp_gauss1 (c : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (c * t - c ^ 2 / 2)) ∂(gaussianReal 0 1) = 1 := by
  have hint : Integrable (fun t => Real.exp (c * t - c ^ 2 / 2)) (gaussianReal 0 1) := by
    have := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).const_mul
      (Real.exp (-(c ^ 2 / 2)))
    refine this.congr (ae_of_all _ (fun t => ?_))
    simp only
    rw [← Real.exp_add]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun t => (Real.exp_pos _).le))]
  have : ∫ t, Real.exp (c * t - c ^ 2 / 2) ∂(gaussianReal 0 1) =
      Real.exp (-(c ^ 2 / 2)) * mgf id (gaussianReal 0 1) c := by
    rw [mgf, ← integral_const_mul]
    congr 1; ext t
    rw [← Real.exp_add]; simp only [id]; ring_nf
  rw [this, mgf_id_gaussianReal, ← Real.exp_add]
  simp

lemma lintegral_mgf_pi {m : ℕ} (u : Fin m → ℝ) (lam : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lam * ∑ j, z j * u j - lam ^ 2 / 2 * ∑ j, u j ^ 2))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) = 1 := by
  have e : ∀ z : Fin m → ℝ,
      ENNReal.ofReal (Real.exp (lam * ∑ j, z j * u j - lam ^ 2 / 2 * ∑ j, u j ^ 2)) =
      ∏ j, (fun (j : Fin m) (z : Fin m → ℝ) =>
        ENNReal.ofReal (Real.exp ((lam * u j) * z j - (lam * u j) ^ 2 / 2))) j z := by
    intro z
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [lintegral_congr e]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (iIndepFun_pi (X := fun (j : Fin m) (t : ℝ) =>
        ENNReal.ofReal (Real.exp ((lam * u j) * t - (lam * u j) ^ 2 / 2)))
      (fun j => by fun_prop))
    (fun j => by fun_prop)]
  refine Finset.prod_eq_one (fun j _ => ?_)
  rw [(measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) j).lintegral_comp
    (f := fun t => ENNReal.ofReal (Real.exp ((lam * u j) * t - (lam * u j) ^ 2 / 2)))
    (by fun_prop)]
  exact lintegral_exp_gauss1 _

lemma measurable_Wf (σ : ℝ≥0) (lam : ℝ) : Measurable (Wf D σ lam) := by
  unfold Wf
  exact Measurable.lintegral_prod_right'
    (f := fun p : (Fin (N 0) → ℝ) × Th N => ENNReal.ofReal (Real.exp (Ffun D lam p.1 p.2)))
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_Ffun D lam))).measurable

lemma lintegral_Wf (σ : ℝ≥0) (lam : ℝ) :
    ∫⁻ z, Wf D σ lam z ∂(Measure.pi fun _ : Fin (N 0) => gaussianReal 0 1) = 1 := by
  unfold Wf
  have hm : Measurable (Function.uncurry fun (z : Fin (N 0) → ℝ) (θ : Th N) =>
      ENNReal.ofReal (Real.exp (Ffun D lam z θ))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_Ffun D lam))).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have : ∀ θ : Th N, ∫⁻ z, ENNReal.ofReal (Real.exp (Ffun D lam z θ))
      ∂(Measure.pi fun _ : Fin (N 0) => gaussianReal 0 1) = 1 := by
    intro θ
    unfold Ffun vfun
    exact lintegral_mgf_pi (uvec D θ) lam
  simp_rw [this]
  simp

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma lintegral_W_slot (σ : ℝ≥0) (lam : ℝ) :
    ∫⁻ G, Wf D σ lam (G 0).ofLp ∂(slotLaw N) = 1 := by
  unfold slotLaw
  rw [(measurePreserving_eval (fun a => gaussVec (N a)) 0).lintegral_comp
    (f := fun y : Vec (N 0) => Wf D σ lam y.ofLp) ((measurable_Wf D σ lam).comp (by fun_prop))]
  unfold gaussVec
  rw [← map_pi_eq_stdGaussian, lintegral_map (f := fun y : Vec (N 0) => Wf D σ lam y.ofLp)
    ((measurable_Wf D σ lam).comp (by fun_prop)) (by fun_prop)]
  simpa using lintegral_Wf D σ lam


/-! ## Part 7. The injective norm `Z` -/

/-- The shift attached to unit-ball points `x_1, …, x_b` (slot `0` unused). -/
noncomputable def sx (x : (a : Fin (b + 1)) → Vec (N a)) : Th N :=
  fun a j => if a = 0 then 0 else (x a).ofLp j

lemma ev_eq (x G : (a : Fin (b + 1)) → Vec (N a)) :
    evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G a) =
      ∑ j, (G 0).ofLp j * uvec D (sx x) j := by
  unfold evalT uvec
  have hp : ∀ idx : ((a : Fin (b + 1)) → Fin (N a)),
      ∏ a, (if a ∈ Finset.univ.erase 0 then x a else G a).ofLp (idx a) =
        (G 0).ofLp (idx 0) * ∏ a ∈ TT b, sx x a (idx a) := by
    intro idx
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun a ha => ?_)
      have : a ≠ 0 := Finset.ne_of_mem_erase ha
      have ha' : a ∈ Finset.univ.erase (0 : Fin (b + 1)) := ha
      rw [if_pos ha']
      simp [sx, this]
  simp_rw [hp, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun idx : ((a : Fin (b + 1)) → Fin (N a)) => idx 0)
    (fun idx => D idx * ((G 0).ofLp (idx 0) * ∏ a ∈ TT b, sx x a (idx a)))]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun idx hidx => ?_))
  rw [(Finset.mem_filter.1 hidx).2]
  ring

lemma uvec_flip {k : Fin (b + 1)} (hk : k ∈ TT b) (s : Th N) (j : Fin (N 0)) :
    uvec D (fun a i => if a = k then -s a i else s a i) j = -uvec D s j := by
  unfold uvec
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  rw [← Finset.mul_prod_erase (TT b) _ hk, ← Finset.mul_prod_erase (TT b)
    (fun a => s a (idx a)) hk]
  simp only [if_true]
  have : ∏ a ∈ (TT b).erase k, (if a = k then -s a (idx a) else s a (idx a)) =
      ∏ a ∈ (TT b).erase k, s a (idx a) :=
    Finset.prod_congr rfl (fun a ha => if_neg (Finset.ne_of_mem_erase ha))
  rw [this]
  ring

lemma abs_ev_le (h : Fin (N 0) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hh : ∀ j, |h j| ≤ M) (s : Th N)
    (hs : ∀ a ∈ TT b, ∀ i, |s a i| ≤ 1) :
    |∑ j, h j * uvec D s j| ≤ M * ∑ idx, |D idx| := by
  have huvec : ∀ j, |uvec D s j| ≤
      ∑ idx ∈ Finset.univ.filter (fun idx : ((a : Fin (b + 1)) → Fin (N a)) => idx 0 = j),
        |D idx| := by
    intro j
    unfold uvec
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun idx _ => ?_))
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun a ha => hs a ha _))
  calc |∑ j, h j * uvec D s j| ≤ ∑ j, |h j * uvec D s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, M * ∑ idx ∈ Finset.univ.filter
          (fun idx : ((a : Fin (b + 1)) → Fin (N a)) => idx 0 = j), |D idx| :=
        Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hh j) (huvec j) (abs_nonneg _) hM)
    _ = M * ∑ idx, |D idx| := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]

lemma sx_zero (x : (a : Fin (b + 1)) → Vec (N a)) (j : Fin (N 0)) : sx x 0 j = 0 := by
  simp [sx]

lemma sx_sq (x : (a : Fin (b + 1)) → Vec (N a)) (hx : ∀ a ∈ Finset.univ.erase 0, ‖x a‖ ≤ 1) :
    ∀ a ∈ TT b, ∑ j, sx x a j ^ 2 ≤ 1 := by
  intro a ha
  have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
  simp only [sx, if_neg ha0]
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_one₀ (norm_nonneg _) (hx a ha)

lemma sx_abs (x : (a : Fin (b + 1)) → Vec (N a)) (hx : ∀ a ∈ Finset.univ.erase 0, ‖x a‖ ≤ 1) :
    ∀ a ∈ TT b, ∀ i, |sx x a i| ≤ 1 := by
  intro a ha i
  have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
  simp only [sx, if_neg ha0]
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (x a) i).trans (hx a ha)

/-- The set whose supremum is `Z(G)`. -/
def Zset (G : (a : Fin (b + 1)) → Vec (N a)) : Set ℝ :=
  {t : ℝ | ∃ x : (a : Fin (b + 1)) → Vec (N a), (∀ a ∈ Finset.univ.erase 0, ‖x a‖ ≤ 1) ∧
    t = |evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G a)|}

lemma partialSup_eq (G : (a : Fin (b + 1)) → Vec (N a)) :
    partialSup D (Finset.univ.erase 0) G = sSup (Zset D G) := rfl

lemma Zset_nonempty (G : (a : Fin (b + 1)) → Vec (N a)) : (Zset D G).Nonempty :=
  ⟨_, 0, by simp, rfl⟩

lemma Zset_bdd (G : (a : Fin (b + 1)) → Vec (N a)) :
    ∀ t ∈ Zset D G, t ≤ ‖G 0‖ * ∑ idx, |D idx| := by
  rintro t ⟨x, hx, rfl⟩
  rw [ev_eq]
  exact abs_ev_le D _ _ (norm_nonneg _) (fun j => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (G 0) j) _ (sx_abs x hx)

lemma Zset_bddAbove (G : (a : Fin (b + 1)) → Vec (N a)) : BddAbove (Zset D G) :=
  ⟨_, Zset_bdd D G⟩

lemma Z_nonneg (G : (a : Fin (b + 1)) → Vec (N a)) :
    0 ≤ partialSup D (Finset.univ.erase 0) G := by
  rw [partialSup_eq]
  obtain ⟨t, ht⟩ := Zset_nonempty D G
  obtain ⟨x, hx, rfl⟩ := ht
  exact (abs_nonneg _).trans (le_csSup (Zset_bddAbove D G) ⟨x, hx, rfl⟩)

lemma Z_le (G : (a : Fin (b + 1)) → Vec (N a)) (c : ℝ)
    (h : ∀ x : (a : Fin (b + 1)) → Vec (N a), (∀ a ∈ Finset.univ.erase 0, ‖x a‖ ≤ 1) →
      |evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G a)| ≤ c) :
    partialSup D (Finset.univ.erase 0) G ≤ c := by
  rw [partialSup_eq]
  refine csSup_le (Zset_nonempty D G) ?_
  rintro t ⟨x, hx, rfl⟩
  exact h x hx

lemma Z_lip (G G' : (a : Fin (b + 1)) → Vec (N a)) :
    partialSup D (Finset.univ.erase 0) G ≤ partialSup D (Finset.univ.erase 0) G' +
      (∑ idx, |D idx|) * dist G G' := by
  refine Z_le D G _ (fun x hx => ?_)
  have h1 : |evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G' a)| ≤
      partialSup D (Finset.univ.erase 0) G' := by
    rw [partialSup_eq]; exact le_csSup (Zset_bddAbove D G') ⟨x, hx, rfl⟩
  have h2 : evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G a) -
      evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G' a) =
      ∑ j, (G 0 - G' 0).ofLp j * uvec D (sx x) j := by
    rw [ev_eq, ev_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hd : ‖G 0 - G' 0‖ ≤ dist G G' := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (G - G') 0
  have h3 : |∑ j, (G 0 - G' 0).ofLp j * uvec D (sx x) j| ≤ dist G G' * ∑ idx, |D idx| :=
    abs_ev_le D _ _ dist_nonneg (fun j => by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (G 0 - G' 0) j).trans hd)
      _ (sx_abs x hx)
  have h4 := abs_sub_abs_le_abs_sub
    (evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G a))
    (evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G' a))
  rw [h2] at h4
  linarith

lemma measurable_Z : Measurable (partialSup D (Finset.univ.erase (0 : Fin (b + 1)))) :=
  (LipschitzWith.of_le_add_mul' _ (Z_lip D)).continuous.measurable


/-! ## Part 8. From the Gibbs inequality to moments of `Z` -/

lemma Z_bound (hb : 1 ≤ b) {σ : ℝ≥0} (hσ : σ ≠ 0) (lam : ℝ) (hlam : 0 < lam)
    (G : (a : Fin (b + 1)) → Vec (N a)) :
    ENNReal.ofReal (Real.exp (lam * partialSup D (Finset.univ.erase 0) G -
      lam ^ 2 / 2 * Vσ D σ - b / (2 * σ))) ≤ Wf D σ lam (G 0).ofLp := by
  set W := Wf D σ lam (G 0).ofLp with hWdef
  set c := lam ^ 2 / 2 * Vσ D σ + b / (2 * σ) with hc
  by_cases hWt : W = ⊤
  · rw [hWt]; exact le_top
  set k : Fin (b + 1) := ⟨1, by omega⟩
  have hk0 : k ≠ 0 := by simp [k, Fin.ext_iff]
  have hk : k ∈ TT b := Finset.mem_erase.2 ⟨hk0, Finset.mem_univ _⟩
  have key : ∀ x : (a : Fin (b + 1)) → Vec (N a), (∀ a ∈ Finset.univ.erase 0, ‖x a‖ ≤ 1) →
      ENNReal.ofReal (Real.exp (lam *
        |evalT D (fun a => if a ∈ Finset.univ.erase 0 then x a else G a)| - c)) ≤ W := by
    intro x hx
    rw [ev_eq]
    rcases abs_cases (∑ j, (G 0).ofLp j * uvec D (sx x) j) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      have := gibbs D hσ lam (G 0).ofLp (sx x) (sx_sq x hx) (sx_zero x)
      convert this using 3
      ring
    · rw [h1]
      set s' : Th N := fun a i => if a = k then -sx x a i else sx x a i
      have hs' : ∀ a ∈ TT b, ∑ j, s' a j ^ 2 ≤ 1 := by
        intro a ha
        have := sx_sq x hx a ha
        simp only [s']
        split_ifs
        · simpa using this
        · exact this
      have hs0 : ∀ j, s' 0 j = 0 := by
        intro j; simp only [s', if_neg hk0.symm, sx_zero]
      have := gibbs D hσ lam (G 0).ofLp s' hs' hs0
      have e : ∑ j, (G 0).ofLp j * uvec D s' j = -∑ j, (G 0).ofLp j * uvec D (sx x) j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [uvec_flip D hk]
        ring
      rw [e] at this
      convert this using 3
      ring
  obtain ⟨t0, x0, hx0, ht0⟩ := Zset_nonempty D G
  have hWpos : 0 < W.toReal := by
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ (key x0 hx0))) hWt
    exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hZ : partialSup D (Finset.univ.erase 0) G ≤ (Real.log W.toReal + c) / lam := by
    refine Z_le D G _ (fun x hx => ?_)
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hWt).1 (key x hx)
    have h2 := (Real.le_log_iff_exp_le hWpos).2 h1
    rw [le_div_iff₀ hlam]
    linarith
  have h3 : lam * partialSup D (Finset.univ.erase 0) G - lam ^ 2 / 2 * Vσ D σ - b / (2 * σ) ≤
      Real.log W.toReal := by
    rw [le_div_iff₀ hlam] at hZ
    linarith
  calc ENNReal.ofReal (Real.exp (lam * partialSup D (Finset.univ.erase 0) G -
        lam ^ 2 / 2 * Vσ D σ - b / (2 * σ)))
      ≤ ENNReal.ofReal W.toReal :=
        ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 h3).trans (Real.exp_log hWpos).le)
    _ = W := ENNReal.ofReal_toReal hWt

/-- Copied from Lemma 5.1: `Γ(p+1) ≤ p^p` for `p ≥ 1`. -/
lemma Gamma_add_one_le_rpow_self : ∀ (M : ℕ) (p : ℝ), 1 ≤ p → p ≤ M + 2 →
    Real.Gamma (p + 1) ≤ p ^ p := by
  intro M
  induction M with
  | zero =>
    intro p hp1 hp2
    simp only [Nat.cast_zero, zero_add] at hp2
    have hself : p ≤ p ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 hp1
    rcases hp1.eq_or_lt with h1 | h1
    · subst h1; norm_num
    rcases hp2.eq_or_lt with h2 | h2
    · subst h2
      have : Real.Gamma ((2 : ℝ) + 1) = 2 := by
        rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      rw [this]; norm_num
    have hkey := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 2) (t := 3)
      (a := 2 - p) (b := p - 1) (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
    have h3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [Real.Gamma_two, h3, Real.one_rpow, one_mul,
      show (2 - p) * 2 + (p - 1) * 3 = p + 1 by ring] at hkey
    have hb : (2 : ℝ) ^ (p - 1) ≤ p := by
      have := rpow_one_add_le_one_add_mul_self (s := 1) (p := p - 1) (by norm_num)
        (by linarith) (by linarith)
      norm_num at this; linarith
    linarith
  | succ M ih =>
    intro p hp1 hp2
    by_cases hp : p ≤ M + 2
    · exact ih p hp1 hp
    push Not at hp
    have hp0 : p ≠ 0 := by linarith
    have hq1 : 1 ≤ p - 1 := by linarith
    have hq2 : p - 1 ≤ M + 2 := by push_cast at hp2; linarith
    have hih := ih (p - 1) hq1 hq2
    rw [sub_add_cancel] at hih
    rw [Real.Gamma_add_one hp0]
    have hpp : (p - 1) ^ (p - 1) ≤ p ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc p * Real.Gamma p ≤ p * p ^ (p - 1) := by
          apply mul_le_mul_of_nonneg_left (hih.trans hpp) (by linarith)
      _ = p ^ p := by
          rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf

lemma Gamma_add_one_le {p : ℝ} (hp : 1 ≤ p) : Real.Gamma (p + 1) ≤ p ^ p := by
  obtain ⟨M, hM⟩ := exists_nat_ge p
  exact Gamma_add_one_le_rpow_self M p hp (by linarith)

/-- Copied from Lemma 5.1: exponential tail implies `𝔼 W^p ≤ p^p`. -/
lemma lintegral_rpow_le_of_exp_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ a, 0 ≤ f a)
    (htail : ∀ t : ℝ, 0 < t → μ {a | t < f a} ≤ ENNReal.ofReal (Real.exp (-t)))
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ a, ENNReal.ofReal (f a ^ p) ∂μ ≤ ENNReal.ofReal (p ^ p) := by
  have hp0 : 0 < p := by linarith
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hf0)
    hf.aemeasurable hp0]
  have hint : ∫⁻ t in Set.Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (Real.Gamma p) := by
    calc ∫⁻ t in Set.Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t) * t ^ (p - 1)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          gcongr
          exact htail t ht
      _ = ENNReal.ofReal (Real.Gamma p) := by
          rw [Real.Gamma_eq_integral hp0, ofReal_integral_eq_lintegral_ofReal
            (Real.GammaIntegral_convergent hp0)]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _)
  calc ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ENNReal.ofReal (Real.Gamma p) := by gcongr
    _ = ENNReal.ofReal (Real.Gamma (p + 1)) := by
        rw [← ENNReal.ofReal_mul hp0.le, Real.Gamma_add_one hp0.ne']
    _ ≤ ENNReal.ofReal (p ^ p) := ENNReal.ofReal_le_ofReal (Gamma_add_one_le hp)

lemma eLpNorm_le_of_exp_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ a, 0 ≤ f a)
    (htail : ∀ t : ℝ, 0 < t → μ {a | t < f a} ≤ ENNReal.ofReal (Real.exp (-t)))
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal q := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  have e : ∀ a, ‖f a‖ₑ ^ q = ENNReal.ofReal (f a ^ q) := by
    intro a
    rw [Real.enorm_eq_ofReal (hf0 a), ENNReal.ofReal_rpow_of_nonneg (hf0 a) hq0.le]
  simp_rw [e]
  calc (∫⁻ a, ENNReal.ofReal (f a ^ q) ∂μ) ^ (1 / q) ≤ (ENNReal.ofReal (q ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_le_of_exp_tail μ hf hf0 htail hq) (by positivity)
    _ = ENNReal.ofReal q := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul hq0.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

lemma Vσ_nonneg (σ : ℝ≥0) : 0 ≤ Vσ D σ :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg σ.2 _) (sq_nonneg _))

lemma main_bound (hb : 1 ≤ b) {σ : ℝ≥0} (hσ : σ ≠ 0) {V' : ℝ} (hV' : 0 < V')
    (hVV : Vσ D σ ≤ V') {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (partialSup D (Finset.univ.erase 0)) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
      ENNReal.ofReal (V' * (b / σ + p)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  set a : ℝ := b / σ with ha
  have ha0 : 0 ≤ a := by positivity
  set Z := partialSup D (Finset.univ.erase (0 : Fin (b + 1))) with hZdef
  set Y : ((a : Fin (b + 1)) → Vec (N a)) → ℝ := fun G => max ((Z G ^ 2 / V' - a) / 2) 0
    with hYdef
  have hZm : Measurable Z := measurable_Z D
  have hYm : Measurable Y := by
    simp only [hYdef]
    exact (((hZm.pow_const 2).div_const _).sub_const _).div_const _ |>.max measurable_const
  have hY0 : ∀ G, 0 ≤ Y G := fun G => le_max_right _ _
  have htail : ∀ t : ℝ, 0 < t → slotLaw N {G | t < Y G} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro t ht
    have hat : 0 < a + 2 * t := by linarith
    set lam := Real.sqrt ((a + 2 * t) / V') with hlam
    have hlam0 : 0 < lam := Real.sqrt_pos.2 (div_pos hat hV')
    have hlam2 : lam ^ 2 = (a + 2 * t) / V' := Real.sq_sqrt (div_pos hat hV').le
    have hls : lam * Real.sqrt (V' * (a + 2 * t)) = a + 2 * t := by
      rw [hlam, ← Real.sqrt_mul (div_pos hat hV').le]
      rw [show (a + 2 * t) / V' * (V' * (a + 2 * t)) = (a + 2 * t) ^ 2 by
        field_simp]
      exact Real.sqrt_sq hat.le
    have hsub : {G | t < Y G} ⊆
        {G | ENNReal.ofReal (Real.exp t) ≤ Wf D σ lam (G 0).ofLp} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hG' : t < (Z G ^ 2 / V' - a) / 2 := by
        rcases lt_max_iff.1 hG with h | h
        · exact h
        · linarith
      have hZ2 : V' * (a + 2 * t) < Z G ^ 2 := by
        have : a + 2 * t < Z G ^ 2 / V' := by linarith
        rwa [lt_div_iff₀ hV', mul_comm] at this
      have hZs : Real.sqrt (V' * (a + 2 * t)) < Z G := by
        rw [← Real.sqrt_sq (show 0 ≤ Z G from Z_nonneg D G)]
        exact Real.sqrt_lt_sqrt (by positivity) hZ2
      have hlz : a + 2 * t < lam * Z G := by
        rw [← hls]; exact mul_lt_mul_of_pos_left hZs hlam0
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (Z_bound D hb hσ lam hlam0 G)
      have h1 : lam ^ 2 / 2 * Vσ D σ ≤ lam ^ 2 / 2 * V' :=
        mul_le_mul_of_nonneg_left hVV (by positivity)
      have h2 : lam ^ 2 / 2 * V' = (a + 2 * t) / 2 := by
        rw [hlam2]; field_simp
      have h3 : (b : ℝ) / (2 * σ) = a / 2 := by rw [ha]; field_simp
      rw [h3]
      linarith
    have hWm : AEMeasurable (fun G : (a : Fin (b + 1)) → Vec (N a) => Wf D σ lam (G 0).ofLp)
        (slotLaw N) :=
      ((measurable_Wf D σ lam).comp (by fun_prop)).aemeasurable
    calc slotLaw N {G | t < Y G}
        ≤ slotLaw N {G | ENNReal.ofReal (Real.exp t) ≤ Wf D σ lam (G 0).ofLp} :=
          measure_mono hsub
      _ ≤ (∫⁻ G, Wf D σ lam (G 0).ofLp ∂(slotLaw N)) / ENNReal.ofReal (Real.exp t) :=
          meas_ge_le_lintegral_div hWm (by simpa using Real.exp_pos t) ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (-t)) := by
          rw [lintegral_W_slot, one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos t),
            Real.exp_neg]
  have hq : 1 ≤ p / 2 := by linarith
  have hYL := eLpNorm_le_of_exp_tail (slotLaw N) hYm hY0 htail hq
  have hp0 : 0 < p := by linarith
  have h1 : eLpNorm Z (ENNReal.ofReal p) (slotLaw N) ^ 2 =
      eLpNorm (fun G => ‖Z G‖ ^ (2 : ℝ)) (ENNReal.ofReal (p / 2)) (slotLaw N) := by
    rw [eLpNorm_norm_rpow _ two_pos, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ two_ne_zero, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1]
  have hpt : ∀ G, ‖‖Z G‖ ^ (2 : ℝ)‖ ≤ V' * a + (2 * V') * Y G := by
    intro G
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two, Real.norm_eq_abs,
      sq_abs]
    have : (Z G ^ 2 / V' - a) / 2 ≤ Y G := le_max_left _ _
    have h' : Z G ^ 2 / V' ≤ a + 2 * Y G := by linarith
    rw [div_le_iff₀ hV'] at h'
    nlinarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hprob : IsProbabilityMeasure (slotLaw N) := by unfold slotLaw; infer_instance
  calc eLpNorm (fun G => ‖Z G‖ ^ (2 : ℝ)) (ENNReal.ofReal (p / 2)) (slotLaw N)
      ≤ eLpNorm (fun G => V' * a + (2 * V') * Y G) (ENNReal.ofReal (p / 2)) (slotLaw N) :=
        eLpNorm_mono_real hpt
    _ ≤ eLpNorm (fun _ => V' * a) (ENNReal.ofReal (p / 2)) (slotLaw N) +
          eLpNorm (fun G => (2 * V') * Y G) (ENNReal.ofReal (p / 2)) (slotLaw N) :=
        eLpNorm_add_le aestronglyMeasurable_const
          (hYm.const_mul _).aestronglyMeasurable hp1
    _ = ENNReal.ofReal (V' * a) +
          ENNReal.ofReal (2 * V') * eLpNorm Y (ENNReal.ofReal (p / 2)) (slotLaw N) := by
        rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one,
          show (fun G => (2 * V') * Y G) = (2 * V') • Y from rfl, eLpNorm_const_smul,
          Real.enorm_eq_ofReal (by positivity), Real.enorm_eq_ofReal (by positivity)]
    _ ≤ ENNReal.ofReal (V' * a) + ENNReal.ofReal (2 * V') * ENNReal.ofReal (p / 2) := by
        gcongr
    _ = ENNReal.ofReal (V' * (a + p)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring

end VSPSqrt.Lemma62Aux

open VSPSqrt VSPSqrt.Lemma62Aux MeasureTheory ProbabilityTheory Complex in
theorem solution {b : ℕ} (hb : 1 ≤ b) {N : Fin (b + 1) → ℕ} (D : Tensor ℝ (b + 1) N)
    (p : ℝ) (hp : 2 ≤ p) :
    ENNReal.ofReal (p ^ b) *
        eLpNorm (partialSup D (Finset.univ.erase 0)) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
      ENNReal.ofReal (((b : ℝ) ^ 2 + 1) *
        ∑ I ∈ (Finset.univ.erase (0 : Fin (b + 1))).powerset,
          (b : ℝ) ^ ((I.card : ℝ) - b) * p ^ (I.card + 1) * partNorm D (slotBlocks I) ^ 2) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hp0 : 0 < p := by linarith
  set σ : NNReal := ⟨1 / (b * p), by positivity⟩ with hσdef
  have hσr : (σ : ℝ) = 1 / (b * p) := rfl
  have hσ : σ ≠ 0 := by
    intro h
    have : (σ : ℝ) = 0 := by rw [h]; rfl
    rw [hσr] at this
    have : (0 : ℝ) < 1 / (b * p) := by positivity
    linarith
  have hab : (b : ℝ) / σ = b ^ 2 * p := by
    rw [hσr]; field_simp
  have hc : 0 < (b : ℝ) / σ + p := by rw [hab]; positivity
  have hV0 := Vσ_nonneg D σ
  have key : eLpNorm (partialSup D (Finset.univ.erase 0)) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
      ENNReal.ofReal (Vσ D σ * (b / σ + p)) := by
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    have hε' : (0 : ℝ) < ε := hε
    have hpos : 0 < (ε : ℝ) / (b / σ + p) := div_pos hε' hc
    have := main_bound D hb hσ (V' := Vσ D σ + ε / (b / σ + p)) (by linarith) (by linarith) hp
    refine this.trans (le_of_eq ?_)
    rw [add_mul, div_mul_cancel₀ _ hc.ne', ENNReal.ofReal_add (mul_nonneg hV0 hc.le) hε'.le,
      ENNReal.ofReal_coe_nnreal]
  calc ENNReal.ofReal (p ^ b) *
        eLpNorm (partialSup D (Finset.univ.erase 0)) (ENNReal.ofReal p) (slotLaw N) ^ 2
      ≤ ENNReal.ofReal (p ^ b) * ENNReal.ofReal (Vσ D σ * (b / σ + p)) := by gcongr
    _ = ENNReal.ofReal (p ^ b * (Vσ D σ * (b / σ + p))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by
        congr 1
        unfold Vσ
        rw [hab, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I hI => ?_)
        have hsub : I ⊆ TT b := Finset.mem_powerset.1 hI
        have hk : I.card ≤ b := by
          have := Finset.card_le_card hsub
          rwa [card_TT] at this
        obtain ⟨m, hm⟩ : ∃ m, b = I.card + m := ⟨b - I.card, by omega⟩
        have hcard : ((TT b) \ I).card = m := by
          rw [Finset.card_sdiff_of_subset hsub, card_TT]; omega
        have hpb : p ^ b = p ^ I.card * p ^ m := by rw [← pow_add, ← hm]
        have hr : (b : ℝ) ^ ((I.card : ℝ) - b) = ((b : ℝ) ^ m)⁻¹ := by
          rw [show (I.card : ℝ) - b = -(m : ℝ) by
            rw [show (b : ℝ) = ((I.card + m : ℕ) : ℝ) by rw [← hm]]; push_cast; ring,
            Real.rpow_neg hb0.le, Real.rpow_natCast]
        rw [hcard, hpb, hr, hσr, one_div, mul_inv, mul_pow, inv_pow, inv_pow]
        field_simp
        ring
