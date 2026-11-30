-- Prove2me | solution 1 for IncoherentPurity.Adaptive.mixedness_likelihood_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:21:58.500656+00:00
-- url     : https://prove2.me/submissions/0c0a25d8-5112-45ae-a99b-75942baf4fef

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_52.hex_19.Thm_IncoherentPurity_Adaptive_gaussian_product_recursion
import Theorems.hex_52.hex_af.Thm_IncoherentPurity_Adaptive_likelihood_bootstrap
import Theorems.hex_43.hex_99.Thm_IncoherentPurity_Adaptive_psd_signed_sum
import Theorems.hex_64.hex_db.Thm_IncoherentPurity_Adaptive_povm_second_moment
import Theorems.hex_c0.hex_2c.Thm_IncoherentPurity_Adaptive_gue_opnorm_tail
import Theorems.hex_0c.hex_b9.Thm_IncoherentPurity_Adaptive_chi_square_lower_tail
import Theorems.hex_8d.hex_9e.Thm_IncoherentPurity_Adaptive_vector_martingale_maximal
import Theorems.hex_fb.hex_b0.Thm_IncoherentPurity_Adaptive_stopped_ratio_martingale
import Theorems.hex_b3.hex_5c.Thm_IncoherentPurity_Adaptive_squared_likelihood_bound

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace AuxMLC

instance prior_prob (m : ℕ) (v : ℝ) : IsProbabilityMeasure (gaussianPrior m v) := by
  unfold gaussianPrior; infer_instance

/-! ### Vector algebra -/

lemma dot_comm' {m : ℕ} (u w : Vec m) : dot u w = dot w u := by
  unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_sum_smul {m : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (z : ι → Vec m) (w : Vec m) :
    dot (∑ i ∈ s, c i • z i) w = ∑ i ∈ s, c i * dot (z i) w := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma normSq_nonneg' {m : ℕ} (u : Vec m) : 0 ≤ normSq u := by
  unfold normSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma dot_sq_le {m : ℕ} (u w : Vec m) : dot u w ^ 2 ≤ normSq u * normSq w := by
  unfold normSq dot
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  simpa [sq] using this

lemma abs_dot_le {m : ℕ} (u w : Vec m) :
    |dot u w| ≤ Real.sqrt (normSq u) * Real.sqrt (normSq w) := by
  rw [← Real.sqrt_mul (normSq_nonneg' u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (dot_sq_le u w)

lemma abs_coord_le {m : ℕ} (u : Vec m) (i : Fin m) : |u i| ≤ Real.sqrt (normSq u) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold normSq dot
  have := Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j))
    (Finset.mem_univ i)
  simpa [sq] using this

lemma continuous_dot_right {m : ℕ} (u : Vec m) : Continuous (fun θ : Vec m => dot u θ) := by
  unfold dot; fun_prop

lemma continuous_normSq {m : ℕ} : Continuous (fun θ : Vec m => normSq θ) := by
  unfold normSq dot; fun_prop

/-! ### Gaussian integrability of products of affine functions -/

lemma abs_one_add_le_exp (y : ℝ) : |1 + y| ≤ Real.exp |y| := by
  have := Real.add_one_le_exp |y|
  have h2 := abs_add_le 1 y
  simp at h2; linarith

lemma integrable_exp_abs_gauss (c : ℝ) (v : ℝ) :
    Integrable (fun x => Real.exp (c * |x|)) (gaussianReal 0 (Real.toNNReal v)) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_nonpos hx]; have : c * -x = -c * x := by ring
    rw [this]; linarith [Real.exp_pos (c * x)]

lemma integrable_exp_sum_abs {m : ℕ} (c : Fin m → ℝ) (v : ℝ) :
    Integrable (fun θ : Vec m => Real.exp (∑ j, c j * |θ j|)) (gaussianPrior m v) := by
  have : (fun θ : Vec m => Real.exp (∑ j, c j * |θ j|)) =
      fun θ => ∏ j, Real.exp (c j * |θ j|) := by
    funext θ; rw [Real.exp_sum]
  rw [this]
  unfold gaussianPrior
  exact Integrable.fintype_prod (f := fun j x => Real.exp (c j * |x|))
    (fun j => integrable_exp_abs_gauss (c j) v)

lemma abs_dot_le_sum {m : ℕ} (u θ : Vec m) : |dot u θ| ≤ ∑ j, |u j| * |θ j| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

lemma integrable_prod_pow {m : ℕ} (v : ℝ) (z : ℕ → Vec m) (S : Finset ℕ) (k : ℕ) :
    Integrable (fun θ => (∏ i ∈ S, (1 + dot (z i) θ)) ^ k) (gaussianPrior m v) := by
  refine (integrable_exp_sum_abs (fun j => (k : ℝ) * ∑ i ∈ S, |z i j|) v).mono'
    (by
      refine Continuous.aestronglyMeasurable ?_
      have := fun i => continuous_dot_right (z i)
      fun_prop) (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_pow, Finset.abs_prod]
  have h1 : ∏ i ∈ S, |1 + dot (z i) θ| ≤ Real.exp (∑ i ∈ S, ∑ j, |z i j| * |θ j|) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
    exact (abs_one_add_le_exp _).trans (Real.exp_le_exp.2 (abs_dot_le_sum _ _))
  calc (∏ i ∈ S, |1 + dot (z i) θ|) ^ k ≤ (Real.exp (∑ i ∈ S, ∑ j, |z i j| * |θ j|)) ^ k :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => abs_nonneg _) h1 k
    _ = Real.exp (∑ j, (k : ℝ) * (∑ i ∈ S, |z i j|) * |θ j|) := by
        rw [← Real.exp_nat_mul]; congr 1
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Truncation filtration on transcripts -/

section Filt
variable {d : ℕ} (P : Protocol d)

def tr (t : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (h.1, fun i => if i < t then h.2 i else Sum.inl ())

lemma measurable_tr (t : ℕ) : Measurable (tr P t) := by
  unfold tr
  refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
  by_cases hi : i < t
  · simp only [hi, if_true]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hi, if_false]; exact measurable_const

lemma tr_tr {k t : ℕ} (hkt : k ≤ t) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    tr P k (tr P t h) = tr P k h := by
  unfold tr
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i < k
  · have : i < t := lt_of_lt_of_le hi hkt
    simp [hi, this]
  · simp [hi]

set_option warn.classDefReducibility false in
def Fil (t : ℕ) : MeasurableSpace (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  MeasurableSpace.comap (tr P t) inferInstance

lemma Fil_le (t : ℕ) : Fil P t ≤ (inferInstance : MeasurableSpace (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) :=
  (measurable_tr P t).comap_le

lemma meas_Fil_of_inv {β : Type*} [MeasurableSpace β] (t : ℕ)
    (f : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → β) (hf : Measurable f)
    (hinv : ∀ h, f h = f (tr P t h)) : Measurable[Fil P t] f := by
  have : f = f ∘ tr P t := funext hinv
  rw [this]
  exact hf.comp (comap_measurable (tr P t))

lemma Fil_mono : Monotone (Fil P) := by
  intro k t hkt
  have : Measurable[Fil P t] (tr P k) :=
    meas_Fil_of_inv P t (tr P k) (measurable_tr P k) fun h => (tr_tr P hkt h).symm
  exact this.comap_le

lemma mem_iff_of_Fil (t : ℕ) {s : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))}
    (hs : MeasurableSet[Fil P t] s) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    h ∈ s ↔ tr P t h ∈ s := by
  obtain ⟨s', _, rfl⟩ := hs
  simp only [Set.mem_preimage, tr_tr P le_rfl]

end Filt

/-! ### Conditional expectation helpers -/

lemma condExp_zero_of_setIntegral {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ)
    (h0 : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ = 0) : condExp m μ f =ᵐ[μ] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun s _ _ => integrableOn_zero)
    (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp [h0 s hs]

/-! ### Likelihood functionals along a transcript -/

section Lik
variable {d : ℕ} {P : Protocol d} {m : ℕ}

/-- `L(S)(x) = E_θ ∏_{i∈S} (1 + ⟨a_i(x), θ⟩)` (CLHL22 eq. (16)). -/
def Lf (v : ℝ) (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec m) (S : Finset ℕ)
    (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : ℝ :=
  ∫ θ, ∏ i ∈ S, (1 + dot (a i x) θ) ∂gaussianPrior m v

def Kf (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec m) (t : ℕ)
    (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : Vec m :=
  ∑ s ∈ Finset.range t, a s x

/-- `H(x_{<t})` of CLHL22 §6.2. -/
def Hf (v : ℝ) (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec m) (t : ℕ)
    (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : Vec m :=
  ∑ i ∈ Finset.range t, (Lf v a ((Finset.range t).erase i) x / Lf v a (Finset.range t) x) • a i x

def Gs (κ : ℝ) (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec m) (t : ℕ) :
    Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  {x | ∀ u ≤ t, normSq (Kf a u x) ≤ κ ^ 2}

lemma measurable_dot_comp {α : Type*} [MeasurableSpace α] {f g : α → Vec m}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => dot (f x) (g x)) := by
  unfold dot
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

lemma measurable_Lf (v : ℝ) (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec m)
    (ha : ∀ t, Measurable (a t)) (S : Finset ℕ) : Measurable (Lf v a S) := by
  have hj : Measurable (fun q : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × Vec m =>
      ∏ i ∈ S, (1 + dot (a i q.1) q.2)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact measurable_const.add (measurable_dot_comp ((ha i).comp measurable_fst) measurable_snd)
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := gaussianPrior m v)).measurable

variable (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec m)
  (hadapt : ∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ()))

include hadapt in
lemma a_tr {i t : ℕ} (hit : i < t) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    a i (tr P t x) = a i x := by
  have h1 := hadapt i (tr P t x)
  have h2 := hadapt i x
  change a i (tr P t x) = a i (tr P (i+1) (tr P t x)) at h1
  change a i x = a i (tr P (i+1) x) at h2
  rw [h1, tr_tr P (by omega), ← h2]

include hadapt in
lemma Lf_tr (v : ℝ) {S : Finset ℕ} {t : ℕ} (hS : S ⊆ Finset.range t)
    (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : Lf v a S x = Lf v a S (tr P t x) := by
  unfold Lf
  refine integral_congr_ae (ae_of_all _ fun θ => Finset.prod_congr rfl fun i hi => ?_)
  rw [a_tr a hadapt (Finset.mem_range.1 (hS hi))]

include hadapt in
lemma Kf_tr {u t : ℕ} (hut : u ≤ t) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Kf a u x = Kf a u (tr P t x) := by
  unfold Kf
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [a_tr a hadapt (lt_of_lt_of_le (Finset.mem_range.1 hi) hut)]

include hadapt in
lemma Hf_tr (v : ℝ) (t : ℕ) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Hf v a t x = Hf v a t (tr P t x) := by
  unfold Hf
  rw [← Lf_tr a hadapt v (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Lf_tr a hadapt v (Finset.erase_subset _ _), a_tr a hadapt (Finset.mem_range.1 hi)]

include hadapt in
lemma Gs_tr (κ : ℝ) (t : ℕ) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    x ∈ Gs κ a t ↔ tr P t x ∈ Gs κ a t := by
  unfold Gs
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun u => imp_congr_right fun hu => ?_
  rw [← Kf_tr a hadapt hu]

lemma measurable_Kf (ha : ∀ t, Measurable (a t)) (u : ℕ) : Measurable (Kf a u) := by
  unfold Kf
  exact Finset.measurable_sum _ fun i _ => ha i

lemma measurable_Hf (ha : ∀ t, Measurable (a t)) (v : ℝ) (t : ℕ) : Measurable (Hf v a t) := by
  unfold Hf
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_Lf v a ha _).div (measurable_Lf v a ha _)).smul (ha i)

lemma measurableSet_Gs (ha : ∀ t, Measurable (a t)) (κ : ℝ) (t : ℕ) :
    MeasurableSet (Gs κ a t) := by
  have : Gs κ a t = ⋂ u ∈ Finset.range (t+1), {x | normSq (Kf a u x) ≤ κ ^ 2} := by
    ext x; simp [Gs]
  rw [this]
  refine Finset.measurableSet_biInter _ fun u _ => ?_
  exact measurableSet_le ((measurable_dot_comp (measurable_Kf a ha u) (measurable_Kf a ha u)))
    measurable_const

lemma Lf_empty (v : ℝ) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : Lf v a ∅ x = 1 := by
  simp [Lf]

lemma Lf_rec (v : ℝ) (hv : 0 ≤ v) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) (S : Finset ℕ)
    (j : ℕ) (hj : j ∉ S) :
    Lf v a (insert j S) x =
      Lf v a S x + v * ∑ i ∈ S, dot (a i x) (a j x) * Lf v a (S.erase i) x :=
  gaussian_product_recursion m v hv (fun i => a i x) S j hj

lemma Lf_step (v : ℝ) (hv : 0 ≤ v) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) (t : ℕ)
    (hL : Lf v a (Finset.range t) x ≠ 0) :
    Lf v a (Finset.range (t+1)) x =
      Lf v a (Finset.range t) x * (1 + v * dot (Hf v a t x) (a t x)) := by
  rw [Finset.range_add_one, Lf_rec a v hv x _ t (by simp)]
  unfold Hf
  rw [dot_sum_smul, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

end Lik

/-! ### Consequences of the hypotheses on the tilt -/

lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma sqrt_normSq_le_of {m : ℕ} {u : Vec m} {c : ℝ} (hc : 0 ≤ c) (h : normSq u ≤ c ^ 2) :
    Real.sqrt (normSq u) ≤ c := by
  rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h

section Hyp
variable {d : ℕ} {E : Encoding d} {P : Protocol d}
  (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) [IsProbabilityMeasure μ] (N : ℕ)
  (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d))
  (ham : ∀ t, Measurable (a t))
  (hadapt : ∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ()))
  (hpsd : ∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef)
  (hcent : ∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0)

include hpsd in
lemma a_normSq_le (t : ℕ) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    normSq (a t x) ≤ (d : ℝ) ^ 2 :=
  (psd_signed_sum E (fun i => a i x) {t} (by simp [hpsd])).1 t (by simp)

include hpsd in
lemma a_coord_le (t : ℕ) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) (i : Fin (gaussDim d)) :
    |a t x i| ≤ d :=
  (abs_coord_le _ i).trans (sqrt_normSq_le_of (Nat.cast_nonneg d) (a_normSq_le a hpsd t x))

omit [IsProbabilityMeasure μ] in
include hcent in
lemma cent_bdd (t : ℕ) (ht : t < N) (g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ)
    (hg : Measurable g) (C : ℝ) (hgC : ∀ h, |g h| ≤ C)
    (hinv : ∀ h, g h = g (tr P t h)) (i : Fin (gaussDim d)) :
    ∫ h, g h * a t h i ∂μ = 0 := by
  set C' := max C 0 + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have key := hcent t ht (fun h => g h / C') (hg.div_const C')
    (fun h => by
      rw [abs_div, abs_of_pos hC'pos, div_le_one hC'pos]
      exact (hgC h).trans (by rw [hC']; linarith [le_max_left C 0]))
    (fun h => by rw [hinv h]; rfl) i
  have : (fun h => g h * a t h i) = fun h => C' * (g h / C' * a t h i) := by
    funext h; field_simp
  rw [this, integral_const_mul, key, mul_zero]

include ham hadapt in
lemma meas_a_Fil (t : ℕ) (i : Fin (gaussDim d)) : Measurable[Fil P (t+1)] (fun x => a t x i) :=
  meas_Fil_of_inv P (t+1) _ ((measurable_pi_apply i).comp (ham t)) fun h => by
    rw [hadapt t h]; rfl

include ham hpsd hcent in
lemma condExp_a (t : ℕ) (ht : t < N) (i : Fin (gaussDim d)) :
    condExp (Fil P t) μ (fun x => a t x i) =ᵐ[μ] 0 := by
  have hai : Measurable (fun x => a t x i) := (measurable_pi_apply i).comp (ham t)
  refine condExp_zero_of_setIntegral (Fil_le P t)
    (integrable_of_abs_le hai d (fun x => a_coord_le a hpsd t x i)) fun s hs => ?_
  have hsm : MeasurableSet s := Fil_le P t s hs
  rw [← integral_indicator hsm]
  have : s.indicator (fun x => a t x i) = fun x => s.indicator (fun _ => (1 : ℝ)) x * a t x i := by
    funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [this]
  refine cent_bdd μ N a hcent t ht _ (measurable_const.indicator hsm) 1 (fun h => ?_) (fun h => ?_) i
  · by_cases hx : h ∈ s <;> simp [hx]
  · have := mem_iff_of_Fil P t hs h
    by_cases hx : h ∈ s
    · simp [hx, this.1 hx]
    · simp [hx, (not_congr this).1 hx]

include ham hadapt hpsd hcent in
/-- The tilt is normalized: `E_μ ∏_{t<N} (1 + ⟨a_t, θ⟩) = 1` (martingale property). -/
lemma integral_tilt (θ : Vec (gaussDim d)) :
    ∫ x, ∏ t ∈ Finset.range N, (1 + dot (a t x) θ) ∂μ = 1 := by
  set c := 1 + (d : ℝ) * Real.sqrt (normSq θ) with hc
  have hfac : ∀ t x, |1 + dot (a t x) θ| ≤ c := fun t x => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have := abs_dot_le (a t x) θ
    have h2 := sqrt_normSq_le_of (Nat.cast_nonneg d) (a_normSq_le a hpsd t x)
    have h3 := Real.sqrt_nonneg (normSq θ)
    nlinarith
  have hmeasP : ∀ k, Measurable (fun x => ∏ t ∈ Finset.range k, (1 + dot (a t x) θ)) := fun k =>
    Finset.measurable_prod _ fun t _ => measurable_const.add
      (measurable_dot_comp (ham t) measurable_const)
  have hbddP : ∀ k x, |∏ t ∈ Finset.range k, (1 + dot (a t x) θ)| ≤ c ^ k := fun k x => by
    rw [Finset.abs_prod]
    calc ∏ t ∈ Finset.range k, |1 + dot (a t x) θ| ≤ ∏ t ∈ Finset.range k, c :=
          Finset.prod_le_prod (fun t _ => abs_nonneg _) fun t _ => hfac t x
      _ = c ^ k := by simp
  have main : ∀ k, k ≤ N → ∫ x, ∏ t ∈ Finset.range k, (1 + dot (a t x) θ) ∂μ = 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have hsplit : (fun x => ∏ t ∈ Finset.range (k+1), (1 + dot (a t x) θ)) =
          fun x => (∏ t ∈ Finset.range k, (1 + dot (a t x) θ)) +
            ∑ j, θ j * ((∏ t ∈ Finset.range k, (1 + dot (a t x) θ)) * a k x j) := by
        funext x
        rw [Finset.prod_range_succ, mul_add, mul_one]
        congr 1
        unfold dot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hint : ∀ j, Integrable (fun x => (∏ t ∈ Finset.range k, (1 + dot (a t x) θ)) * a k x j) μ :=
        fun j => integrable_of_abs_le ((hmeasP k).mul ((measurable_pi_apply j).comp (ham k)))
          (c ^ k * d) fun x => by
            rw [abs_mul]
            exact mul_le_mul (hbddP k x) (a_coord_le a hpsd k x j) (abs_nonneg _)
              (pow_nonneg (by positivity) _)
      rw [hsplit, integral_add (integrable_of_abs_le (hmeasP k) _ (hbddP k))
        (integrable_finsetSum _ fun j _ => (hint j).const_mul _), ih (by omega),
        integral_finsetSum _ fun j _ => (hint j).const_mul _]
      have h0 : ∀ j, ∫ x, θ j * ((∏ t ∈ Finset.range k, (1 + dot (a t x) θ)) * a k x j) ∂μ = 0 :=
        fun j => by
          rw [integral_const_mul, cent_bdd μ N a hcent k hkN _ (hmeasP k) _ (hbddP k) (fun h => ?_) j,
            mul_zero]
          refine Finset.prod_congr rfl fun t ht => ?_
          rw [a_tr a hadapt (Finset.mem_range.1 ht)]
      simp [h0]
  exact main N le_rfl

end Hyp

/-! ### The martingale part (CLHL22 Proposition 6.4) -/

/-- The bound on `‖H‖` produced by the bootstrap. -/
def hb (d N : ℕ) (κ : ℝ) (D : ℕ) : ℝ :=
  2 * (κ + d * D) + 2 * (κ + 2 * N * Real.sqrt d) / 8 ^ D

/-- `w(u)ᵢ = Re tr(Bᵢ H_u²)`. -/
def wv {d : ℕ} (E : Encoding d) (u : Vec (gaussDim d)) : Vec (gaussDim d) :=
  fun i => (E.basis i * (perturbation E u * perturbation E u)).trace.re

lemma continuous_wv {d : ℕ} (E : Encoding d) : Continuous (wv E) := by
  unfold wv perturbation
  refine continuous_pi fun i => ?_
  refine Complex.continuous_re.comp ?_
  refine (continuous_id.matrix_trace).comp ?_
  fun_prop

lemma exists_bound_wv {d : ℕ} (E : Encoding d) (R : ℝ) :
    ∃ C, ∀ u : Vec (gaussDim d), normSq u ≤ R ^ 2 → ∀ j, |wv E u j| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec (gaussDim d)) |R|).exists_bound_of_continuousOn
    (continuous_wv E).continuousOn
  refine ⟨C, fun u hu j => ?_⟩
  have hu' : u ∈ Metric.closedBall (0 : Vec (gaussDim d)) |R| := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
    intro i
    rw [Real.norm_eq_abs]
    exact (abs_coord_le u i).trans (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu)
  exact (norm_le_pi_norm (wv E u) j).trans (hC u hu')

section Mart
variable {d : ℕ} {E : Encoding d} {P : Protocol d}
  (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) [IsProbabilityMeasure μ] (N : ℕ)
  (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d))
  (ham : ∀ t, Measurable (a t))
  (hadapt : ∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ()))
  (hpsd : ∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef)
  (hcent : ∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0)
  (v κ : ℝ) (D : ℕ) (hv : 0 ≤ v) (hκ : 0 < κ)
  (hsmall : 20 * v * d * (κ + 2 * N * Real.sqrt d) ≤ 1)

include hpsd hv hκ hsmall in
lemma boot_on_G (t : ℕ) (ht : t ≤ N) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome)))
    (hx : x ∈ Gs κ a t) :
    (∀ S ⊆ Finset.range t, 0 < Lf v a S x) ∧ normSq (Hf v a t x) ≤ hb d N κ D ^ 2 := by
  have hB0 : 0 ≤ κ + 2 * N * Real.sqrt d := by positivity
  have hsigned : ∀ S ⊆ Finset.range t, ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) →
      normSq (∑ i ∈ S, b i • a i x) ≤ (κ + 2 * N * Real.sqrt d) ^ 2 := by
    intro S hS b hb'
    have h1 := (psd_signed_sum E (fun i => a i x) (Finset.range t) (fun i _ => hpsd i x)).2 S hS b hb'
    have h2 : Real.sqrt (normSq (∑ i ∈ Finset.range t, a i x)) ≤ κ :=
      sqrt_normSq_le_of hκ.le (hx t le_rfl)
    have h3 : (Finset.range t).card * Real.sqrt d ≤ N * Real.sqrt d := by
      rw [Finset.card_range]; gcongr
    have h4 : Real.sqrt (normSq (∑ i ∈ S, b i • a i x)) ≤ κ + 2 * N * Real.sqrt d := by
      linarith
    have := Real.sq_sqrt (normSq_nonneg' (∑ i ∈ S, b i • a i x))
    rw [← this]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  have hboot := likelihood_bootstrap (gaussDim d) v d (κ + 2 * N * Real.sqrt d) κ hv
    (Nat.cast_nonneg d) hB0 hκ.le (fun i => a i x) (Finset.range t) (fun S => Lf v a S x)
    (Lf_empty a v x) (fun S _ j _ hjS => Lf_rec a v hv x S j hjS)
    (fun i _ => a_normSq_le a hpsd i x) hsigned (hx t le_rfl) (by linarith)
  refine ⟨hboot.1, ?_⟩
  have h5 := hboot.2 D
  have hb0 : 0 ≤ hb d N κ D := by unfold hb; positivity
  have := Real.sq_sqrt (normSq_nonneg' (Hf v a t x))
  rw [← this]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2

/-- one step of the likelihood martingale -/
def xi (t : ℕ) (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : ℝ := v * dot (Hf v a t x) (a t x)

include hpsd hv hκ hsmall in
lemma abs_xi_le (hvh : v * d * hb d N κ D ≤ 1) (t : ℕ) (ht : t ≤ N)
    (x : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) (hx : x ∈ Gs κ a t) : |xi a v t x| ≤ 1 := by
  have hH := (boot_on_G N a hpsd v κ D hv hκ hsmall t ht x hx).2
  have hb0 : 0 ≤ hb d N κ D := by unfold hb; positivity
  unfold xi
  rw [abs_mul, abs_of_nonneg hv]
  have h1 := abs_dot_le (Hf v a t x) (a t x)
  have h2 := sqrt_normSq_le_of hb0 hH
  have h3 := sqrt_normSq_le_of (Nat.cast_nonneg d) (a_normSq_le a hpsd t x)
  calc v * |dot (Hf v a t x) (a t x)| ≤ v * (hb d N κ D * d) := by
        gcongr
        exact h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) hb0)
    _ = v * d * hb d N κ D := by ring
    _ ≤ 1 := hvh

include ham hadapt in
lemma meas_Hf_Fil (t : ℕ) : Measurable[Fil P t] (Hf v a t) :=
  meas_Fil_of_inv P t _ (measurable_Hf a ham v t) (Hf_tr a hadapt v t)

include ham hadapt in
lemma measSet_Gs_Fil (t : ℕ) : MeasurableSet[Fil P t] (Gs κ a t) := by
  refine ⟨Gs κ a t, measurableSet_Gs a ham κ t, ?_⟩
  ext x
  exact (Gs_tr a hadapt κ t x).symm

include ham hadapt in
lemma meas_xi_Fil (t : ℕ) : Measurable[Fil P (t+1)] (xi a v t) := by
  have h1 : Measurable[Fil P (t+1)] (Hf v a t) :=
    (meas_Hf_Fil a ham hadapt v t).mono (Fil_mono P (Nat.le_succ t)) le_rfl
  have h2 : Measurable[Fil P (t+1)] (a t) :=
    meas_Fil_of_inv P (t+1) _ (ham t) (fun h => hadapt t h)
  unfold xi
  exact (@measurable_dot_comp _ _ (Fil P (t+1)) _ _ h1 h2).const_mul v

end Mart

section Lin
variable {d : ℕ} {E : Encoding d} {P : Protocol d}
  (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) [IsProbabilityMeasure μ] (N : ℕ)
  (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d))
  (ham : ∀ t, Measurable (a t))
  (hpsd : ∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef)
  (hcent : ∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0)

lemma abs_dot_le_of_coord {m : ℕ} (u w : Vec m) (A B : ℝ) (hu : ∀ j, |u j| ≤ A)
    (hw : ∀ j, |w j| ≤ B) : |dot u w| ≤ m * (A * B) := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |u j * w j| ≤ ∑ _j : Fin m, A * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (hu j) (hw j) (abs_nonneg _) ((abs_nonneg _).trans (hu j))
    _ = m * (A * B) := by simp

include ham hpsd hcent in
/-- Conditional centering of `⟨f, a_t⟩` for an `F_t`-measurable bounded `f`, on an
`F_t`-event `G`. -/
lemma condExp_lin_zero (t : ℕ) (ht : t < N) (G : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))))
    (hGm : MeasurableSet G) (hGinv : ∀ x, x ∈ G ↔ tr P t x ∈ G) (c : ℝ)
    (f : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d)) (hf : Measurable f)
    (hfinv : ∀ x, f x = f (tr P t x)) (Cf : ℝ) (hfb : ∀ x ∈ G, ∀ j, |f x j| ≤ Cf) :
    condExp (Fil P t) μ (G.indicator (fun x => c * dot (f x) (a t x))) =ᵐ[μ] 0 := by
  have hF : Measurable (fun x => c * dot (f x) (a t x)) :=
    (measurable_dot_comp hf (ham t)).const_mul c
  have hint : Integrable (G.indicator (fun x => c * dot (f x) (a t x))) μ := by
    refine integrable_of_abs_le (hF.indicator hGm) (|c| * ((gaussDim d) * (|Cf| * d))) fun x => ?_
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx, abs_mul]
      gcongr
      exact abs_dot_le_of_coord _ _ _ _ (fun j => (hfb x hx j).trans (le_abs_self _))
        (fun j => a_coord_le a hpsd t x j)
    · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
  refine condExp_zero_of_setIntegral (Fil_le P t) hint fun s hs => ?_
  have hsm : MeasurableSet s := Fil_le P t s hs
  rw [← integral_indicator hsm]
  set g : Fin (gaussDim d) → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ :=
    fun j => (s ∩ G).indicator (fun x => f x j) with hg
  have hpt : s.indicator (G.indicator (fun x => c * dot (f x) (a t x))) =
      fun x => ∑ j, c * (g j x * a t x j) := by
    funext x
    by_cases hxs : x ∈ s <;> by_cases hxG : x ∈ G <;>
      simp [hg, hxs, hxG, dot, Finset.mul_sum]
  have hgm : ∀ j, Measurable (g j) := fun j =>
    ((measurable_pi_apply j).comp hf).indicator (hsm.inter hGm)
  have hgb : ∀ j x, |g j x| ≤ |Cf| := fun j x => by
    by_cases hx : x ∈ s ∩ G
    · show |(s ∩ G).indicator (fun x => f x j) x| ≤ |Cf|
      rw [Set.indicator_of_mem hx]; exact (hfb x hx.2 j).trans (le_abs_self _)
    · show |(s ∩ G).indicator (fun x => f x j) x| ≤ |Cf|
      rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
  have hginv : ∀ j x, g j x = g j (tr P t x) := fun j x => by
    have h1 := mem_iff_of_Fil P t hs x
    have h2 := hGinv x
    by_cases hx : x ∈ s ∩ G
    · have : tr P t x ∈ s ∩ G := ⟨h1.1 hx.1, h2.1 hx.2⟩
      show (s ∩ G).indicator (fun x => f x j) x = (s ∩ G).indicator (fun x => f x j) (tr P t x)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem this, ← hfinv x]
    · have : tr P t x ∉ s ∩ G := fun h' => hx ⟨h1.2 h'.1, h2.2 h'.2⟩
      show (s ∩ G).indicator (fun x => f x j) x = (s ∩ G).indicator (fun x => f x j) (tr P t x)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem this]
  rw [hpt, integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, cent_bdd μ N a hcent t ht (g j) (hgm j) _ (hgb j) (hginv j) j, mul_zero]
  · intro j _
    refine (integrable_of_abs_le ((hgm j).mul ((measurable_pi_apply j).comp (ham t)))
      (|Cf| * d) fun x => ?_).const_mul c
    show |g j x * a t x j| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hgb j x) (a_coord_le a hpsd t x j) (abs_nonneg _) (abs_nonneg _)

end Lin

section Mart2
variable {d : ℕ} {E : Encoding d} {P : Protocol d}
  (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) [IsProbabilityMeasure μ] (N : ℕ)
  (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d))
  (ham : ∀ t, Measurable (a t))
  (hadapt : ∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ()))
  (hpsd : ∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef)
  (hcent : ∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0)
  (v κ : ℝ) (D : ℕ) (hv : 0 ≤ v) (hκ : 0 < κ)
  (hsmall : 20 * v * d * (κ + 2 * N * Real.sqrt d) ≤ 1)
  (hvh : v * d * hb d N κ D ≤ 1)

include ham hadapt hpsd hcent hv hκ hsmall D in
lemma condExp_xi (t : ℕ) (ht : t < N) :
    condExp (Fil P t) μ ((Gs κ a t).indicator (xi a v t)) =ᵐ[μ] 0 := by
  have hb0 : 0 ≤ hb d N κ D := by unfold hb; positivity
  exact condExp_lin_zero μ N a ham hpsd hcent t ht (Gs κ a t) (measurableSet_Gs a ham κ t)
    (Gs_tr a hadapt κ t) v (Hf v a t) (measurable_Hf a ham v t) (Hf_tr a hadapt v t)
    (hb d N κ D) fun x hx j =>
      (abs_coord_le _ j).trans (sqrt_normSq_le_of hb0
        (boot_on_G N a hpsd v κ D hv hκ hsmall t ht.le x hx).2)

include ham hadapt hpsd hcent hv hκ hsmall hvh in
lemma condExp_xi_sq (t : ℕ) (ht : t < N) :
    condExp (Fil P t) μ ((Gs κ a t).indicator (fun x => xi a v t x ^ 2)) ≤ᵐ[μ]
      fun _ => v ^ 2 * d * hb d N κ D ^ 2 := by
  have hb0 : 0 ≤ hb d N κ D := by unfold hb; positivity
  obtain ⟨Cw, hCw⟩ := exists_bound_wv E (hb d N κ D)
  set G := Gs κ a t with hGdef
  have hGm : MeasurableSet G := measurableSet_Gs a ham κ t
  have hH : ∀ x ∈ G, normSq (Hf v a t x) ≤ hb d N κ D ^ 2 := fun x hx =>
    (boot_on_G N a hpsd v κ D hv hκ hsmall t ht.le x hx).2
  have hmH := measurable_Hf a ham v t
  have hmxi : Measurable (xi a v t) := (measurable_dot_comp hmH (ham t)).const_mul v
  set Y1 := G.indicator (fun x => v ^ 2 * d * normSq (Hf v a t x)) with hY1
  set Y2 := G.indicator (fun x => (v ^ 2 * d) * dot (wv E (Hf v a t x)) (a t x)) with hY2
  have hY1m : Measurable[Fil P t] Y1 := by
    refine meas_Fil_of_inv P t _ ?_ fun x => ?_
    · exact ((measurable_dot_comp hmH hmH).const_mul _).indicator hGm
    · have h1 := Gs_tr a hadapt κ t x
      by_cases hx : x ∈ G
      · rw [hY1, Set.indicator_of_mem hx, Set.indicator_of_mem (h1.1 hx), ← Hf_tr a hadapt v t x]
      · rw [hY1, Set.indicator_of_notMem hx, Set.indicator_of_notMem ((not_congr h1).1 hx)]
  have hY1b : ∀ x, |Y1 x| ≤ v ^ 2 * d * hb d N κ D ^ 2 := fun x => by
    by_cases hx : x ∈ G
    · rw [hY1, Set.indicator_of_mem hx, abs_of_nonneg (by have := normSq_nonneg' (Hf v a t x); positivity)]
      gcongr; exact hH x hx
    · rw [hY1, Set.indicator_of_notMem hx, abs_zero]; positivity
  have hY1i : Integrable Y1 μ := integrable_of_abs_le (hY1m.mono (Fil_le P t) le_rfl) _ hY1b
  have hY2i : Integrable Y2 μ := by
    refine integrable_of_abs_le (((measurable_dot_comp ((continuous_wv E).measurable.comp hmH)
      (ham t)).const_mul _).indicator hGm) (v ^ 2 * d * ((gaussDim d) * (|Cw| * d))) fun x => ?_
    by_cases hx : x ∈ G
    · rw [hY2, Set.indicator_of_mem hx, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      exact abs_dot_le_of_coord _ _ _ _ (fun j => (hCw _ (hH x hx) j).trans (le_abs_self _))
        (fun j => a_coord_le a hpsd t x j)
    · rw [hY2, Set.indicator_of_notMem hx, abs_zero]; positivity
  have hXi : Integrable (G.indicator (fun x => xi a v t x ^ 2)) μ := by
    refine integrable_of_abs_le ((hmxi.pow_const 2).indicator hGm) 1 fun x => ?_
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx, abs_pow]
      have := abs_xi_le N a hpsd v κ D hv hκ hsmall hvh t ht.le x hx
      nlinarith [abs_nonneg (xi a v t x)]
    · rw [Set.indicator_of_notMem hx, abs_zero]; norm_num
  have hle : G.indicator (fun x => xi a v t x ^ 2) ≤ᵐ[μ] Y1 + Y2 := ae_of_all _ fun x => by
    by_cases hx : x ∈ G
    · simp only [Pi.add_apply, hY1, hY2, Set.indicator_of_mem hx, xi]
      have := povm_second_moment E (Hf v a t x) (a t x) (hpsd t x)
      have h2 : (v * dot (Hf v a t x) (a t x)) ^ 2 = v ^ 2 * dot (Hf v a t x) (a t x) ^ 2 := by ring
      rw [h2]
      have h3 : v ^ 2 * d * normSq (Hf v a t x) + v ^ 2 * d * dot (wv E (Hf v a t x)) (a t x) =
          v ^ 2 * ((d : ℝ) * (normSq (Hf v a t x) + dot (wv E (Hf v a t x)) (a t x))) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · simp [hY1, hY2, hx]
  have h1 := condExp_mono (m := Fil P t) hXi (hY1i.add hY2i) hle
  have h2 := condExp_add hY1i hY2i (Fil P t)
  have h3 : condExp (Fil P t) μ Y1 = Y1 :=
    condExp_of_stronglyMeasurable (Fil_le P t) hY1m.stronglyMeasurable hY1i
  have h4 : condExp (Fil P t) μ Y2 =ᵐ[μ] 0 :=
    condExp_lin_zero μ N a ham hpsd hcent t ht G hGm (Gs_tr a hadapt κ t) (v ^ 2 * d)
      (fun x => wv E (Hf v a t x)) ((continuous_wv E).measurable.comp hmH)
      (fun x => by rw [← Hf_tr a hadapt v t x]) Cw (fun x hx j => hCw _ (hH x hx) j)
  filter_upwards [h1, h2, h4] with x hx1 hx2 hx4
  rw [hx2, Pi.add_apply, h3, hx4, Pi.zero_apply, add_zero] at hx1
  exact hx1.trans ((le_abs_self _).trans (hY1b x))

include ham hadapt hpsd hcent hv hκ hsmall hvh in
/-- CLHL22 Claim 6.10 applied: on the good event the likelihood stays close to one. -/
lemma prob_bad_L (r : ℝ) (hr : 0 < r) :
    μ (Gs κ a N ∩ {x | r < |Lf v a (Finset.range N) x - 1|}) ≤
      ENNReal.ofReal ((N : ℝ) * (v ^ 2 * d * hb d N κ D ^ 2) *
        (1 + v ^ 2 * d * hb d N κ D ^ 2) ^ N / r ^ 2) := by
  refine stopped_ratio_martingale μ (Fil P) (Fil_le P) (Fil_mono P) N
    (fun t x => Lf v a (Finset.range t) x) (xi a v) (Gs κ a) _ r (by positivity) hr
    (fun x => by simp [Lf_empty]) (fun t => ?_) (fun t => meas_xi_Fil a ham hadapt v t)
    (fun t => measSet_Gs_Fil a ham hadapt κ t)
    (fun t x hx u hu => hx u (Nat.le_succ_of_le hu)) (fun t ht x hx => ?_)
    (fun t ht x hx => abs_xi_le N a hpsd v κ D hv hκ hsmall hvh t ht.le x hx)
    (fun t ht => condExp_xi μ N a ham hadapt hpsd hcent v κ D hv hκ hsmall t ht)
    (fun t ht => condExp_xi_sq μ N a ham hadapt hpsd hcent v κ D hv hκ hsmall hvh t ht)
  · exact meas_Fil_of_inv P t _ (measurable_Lf v a ham _)
      (Lf_tr a hadapt v (Finset.Subset.refl _))
  · have hpos := (boot_on_G N a hpsd v κ D hv hκ hsmall t ht.le x hx).1 _ (Finset.Subset.refl _)
    exact Lf_step a v hv x t hpos.ne'

include ham hadapt hpsd hcent in
/-- CLHL22 Lemma 6.8 / Claim 6.9 applied. -/
lemma prob_bad_K (hκ : 0 < κ) :
    μ (Gs κ a N)ᶜ ≤ ENNReal.ofReal ((N : ℝ) * (d : ℝ) ^ 2 / κ ^ 2) := by
  have := vector_martingale_maximal μ (Fil P) (Fil_le P) (Fil_mono P) (gaussDim d) N a d
    (fun t i => meas_a_Fil a ham hadapt t i) (fun t x => a_normSq_le a hpsd t x)
    (fun t ht i => condExp_a μ N a ham hpsd hcent t ht i) κ hκ
  refine le_trans (measure_mono fun x hx => ?_) this
  simp only [Gs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u, hu, h⟩

end Mart2


lemma pert_herm {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).IsHermitian := by
  unfold perturbation Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_smul, (E.hermitian i).eq]
  simp

lemma pert_trace {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).trace = 0 := by
  unfold perturbation
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.trace_smul, E.traceless i, smul_zero]

lemma quad_bound {d : ℕ} (A : Op d) (x : Fin d → ℂ) :
    -(opNorm A * (star x ⬝ᵥ x).re) ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  set X : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (A *ᵥ x) = inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have h2 : (star x ⬝ᵥ x).re = ‖X‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  rw [h1, h2]
  have h3 : ‖inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X)‖ ≤ opNorm A * ‖X‖ ^ 2 := by
    calc _ ≤ ‖X‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A X‖ := norm_inner_le_norm _ _
      _ ≤ ‖X‖ * (opNorm A * ‖X‖) := by
          gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm X
      _ = _ := by ring
  have h4 := Complex.abs_re_le_norm (inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X))
  have h5 := neg_abs_le (inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X)).re
  linarith

lemma density_of_small {d : ℕ} (hd : 0 < d) (E : Encoding d) (θ : Vec (gaussDim d))
    (h : opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ))) :
    ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hH : (encoded E θ).IsHermitian := by
    unfold encoded
    refine Matrix.IsHermitian.add ?_ (pert_herm E θ)
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul]; simp
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => ?_), ?_⟩
  · have him := hH.im_star_dotProduct_mulVec_self x
    have hq := quad_bound (perturbation E θ) x
    have hsplit : star x ⬝ᵥ (encoded E θ *ᵥ x) =
        Complex.ofReal (1 / (d : ℝ)) * (star x ⬝ᵥ x) + star x ⬝ᵥ (perturbation E θ *ᵥ x) := by
      unfold encoded
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul]
      congr 1
    have hxx : 0 ≤ (star x ⬝ᵥ x).re := by
      have := dotProduct_star_self_nonneg x
      exact (Complex.nonneg_iff.mp this).1
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simpa using him.symm⟩
    rw [hsplit, Complex.add_re, Complex.re_ofReal_mul]
    have : opNorm (perturbation E θ) * (star x ⬝ᵥ x).re ≤ 1 / (2 * d) * (star x ⬝ᵥ x).re :=
      mul_le_mul_of_nonneg_right h hxx
    have h2 : 1 / (2 * (d : ℝ)) * (star x ⬝ᵥ x).re ≤ 1 / d * (star x ⬝ᵥ x).re := by
      gcongr; linarith
    linarith
  · unfold encoded
    rw [Matrix.trace_add, pert_trace, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, add_zero]
    rw [Complex.real_smul]; push_cast; field_simp


open scoped MatrixOrder in
lemma trace_mul_psd_nonneg {d : ℕ} {A B : Op d} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have := (hA.mul_mul_conjTranspose_same R).trace_nonneg
  rw [star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp this).1

lemma continuous_opNorm_pert {d : ℕ} (E : Encoding d) :
    Continuous (fun θ : Vec (gaussDim d) => opNorm (perturbation E θ)) := by
  unfold opNorm
  refine continuous_norm.comp ?_
  have h1 : Continuous (fun A : Op d => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).toAlgEquiv.toLinearMap
  refine h1.comp ?_
  unfold perturbation
  fun_prop

lemma trace_pert_mul {d : ℕ} (E : Encoding d) (z θ : Vec (gaussDim d)) :
    (perturbation E z * perturbation E θ).trace.re = dot z θ := by
  unfold perturbation dot
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, E.orthonormal]
  simp [Finset.sum_ite_eq, Finset.mem_univ, mul_comm]

lemma one_add_dot_nonneg {d : ℕ} (hd : 0 < d) (E : Encoding d) (z θ : Vec (gaussDim d))
    (hz : ((1 : Op d) + perturbation E z).PosSemidef)
    (hθ : opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ))) : 0 ≤ 1 + dot z θ := by
  have hρ := (density_of_small hd E θ hθ).1
  have h := trace_mul_psd_nonneg hz hρ
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ((1 + perturbation E z) * encoded E θ).trace.re = 1 + dot z θ := by
    unfold encoded
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      pert_trace, Matrix.trace_one]
    simp only [Complex.add_re, Fintype.card_fin, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, trace_pert_mul, pert_trace, Complex.zero_re]
    field_simp
    ring
  linarith

lemma sq_le_eight_pow (k : ℕ) : (k : ℝ) ^ 2 ≤ 8 ^ k := by
  have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc (k : ℝ) ^ 2 ≤ (2 ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
    _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ 8 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- standing numerical hypotheses -/
structure Par (d : ℕ) (η : ℝ) (N : ℕ) : Prop where
  hd : 100 ≤ d
  hη : 0 < η
  hη2 : η ≤ 1 / 10 ^ 4
  hN : (N : ℝ) < 1 / 10 ^ 12 * ((d : ℝ) * Real.sqrt d / η ^ 2)

def vP (d : ℕ) (η : ℝ) : ℝ := 4 * η ^ 2 / (d : ℝ) ^ 3
def κP (d N : ℕ) : ℝ := 8 * (d : ℝ) * Real.sqrt (N + 1)
def DP (N : ℕ) : ℕ := Nat.sqrt N + 1

section
variable {d : ℕ} {η : ℝ} {N : ℕ} (h : Par d η N)
include h

lemma Par.d0 : (0 : ℝ) < d := by
  have : (100 : ℝ) ≤ d := by exact_mod_cast h.hd
  linarith
lemma Par.dR : (100 : ℝ) ≤ d := by exact_mod_cast h.hd
lemma Par.s2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt h.d0.le
lemma Par.s10 : 10 ≤ Real.sqrt d := by
  rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h.dR
lemma Par.sd : Real.sqrt d ≤ d := by
  have := h.s2; have := h.s10; nlinarith
omit h in
lemma q2_eq : Real.sqrt ((N : ℝ) + 1) ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
omit h in
lemma q1_le : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
  rw [Real.one_le_sqrt]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
lemma Par.η2 : η ^ 2 ≤ 1 / 10 ^ 8 := by
  have := pow_le_pow_left₀ h.hη.le h.hη2 2; norm_num at this ⊢; linarith
lemma Par.ηN : η ^ 2 * N ≤ 1 / 10 ^ 12 * d * Real.sqrt d := by
  have hN' : (N : ℝ) < (1 / 10 ^ 12 * d * Real.sqrt d) / η ^ 2 := by
    rw [show (1 / 10 ^ 12 * d * Real.sqrt d) / η ^ 2 = 1 / 10 ^ 12 * (d * Real.sqrt d / η ^ 2) by
      ring]; exact h.hN
  have := (lt_div_iff₀ (by have := h.hη; positivity : (0:ℝ) < η ^ 2)).1 hN'
  linarith
lemma Par.κpos : 0 < κP d N := by
  unfold κP; have := h.d0; have := (q1_le (N := N)); positivity
lemma Par.e : η ^ 2 * Real.sqrt ((N : ℝ) + 1) / d ≤ 1 / 2000 := by
  have hd0 := h.d0
  have h1 : (η ^ 2 * Real.sqrt ((N : ℝ) + 1) / d) ^ 2 = η ^ 2 * (η ^ 2 * N + η ^ 2) / d ^ 2 := by
    rw [div_pow, mul_pow, (q2_eq (N := N))]; ring
  have h2 : η ^ 2 * N + η ^ 2 ≤ 2 * (d : ℝ) ^ 2 := by
    have a1 := h.ηN; have a2 := h.η2; have a3 := h.sd; have a4 := h.dR
    have : 1 / 10 ^ 12 * (d : ℝ) * Real.sqrt d ≤ d ^ 2 := by
      have : 1 / 10 ^ 12 * (d : ℝ) * Real.sqrt d ≤ 1 * d * d := by
        have := mul_le_mul_of_nonneg_left a3 (by positivity : (0:ℝ) ≤ 1 / 10 ^ 12 * d)
        have h5 : 1 / 10 ^ 12 * (d : ℝ) * d ≤ 1 * d * d := by
          have : (1 / 10 ^ 12 : ℝ) * d ≤ 1 * d := by
            exact mul_le_mul_of_nonneg_right (by norm_num) hd0.le
          exact mul_le_mul_of_nonneg_right this hd0.le
        linarith
      nlinarith
    nlinarith
  have h3 : (η ^ 2 * Real.sqrt ((N : ℝ) + 1) / d) ^ 2 ≤ 2 / 10 ^ 8 := by
    rw [h1, div_le_iff₀ (by positivity)]
    calc η ^ 2 * (η ^ 2 * N + η ^ 2) ≤ (1 / 10 ^ 8 : ℝ) * (2 * (d : ℝ) ^ 2) :=
          mul_le_mul h.η2 h2 (by have := h.hη; positivity) (by norm_num)
      _ = 2 / 10 ^ 8 * (d : ℝ) ^ 2 := by ring
  have h4 : 0 ≤ η ^ 2 * Real.sqrt ((N : ℝ) + 1) / d := by positivity
  nlinarith
lemma Par.vdk : vP d η * d * κP d N = 32 * (η ^ 2 * Real.sqrt ((N : ℝ) + 1) / d) := by
  have := h.d0; unfold vP κP; field_simp; ring
lemma Par.vdNs : vP d η * d * N * Real.sqrt d ≤ 4 / 10 ^ 12 := by
  have hd0 := h.d0
  have : vP d η * d * N * Real.sqrt d = 4 * (η ^ 2 * N) * Real.sqrt d / d ^ 2 := by
    unfold vP; field_simp
  rw [this, div_le_iff₀ (by positivity)]
  calc 4 * (η ^ 2 * N) * Real.sqrt d ≤ 4 * (1 / 10 ^ 12 * d * Real.sqrt d) * Real.sqrt d :=
        mul_le_mul_of_nonneg_right (by linarith [h.ηN]) (Real.sqrt_nonneg _)
    _ = 4 / 10 ^ 12 * d ^ 2 := by
        rw [show 4 * (1 / 10 ^ 12 * (d : ℝ) * Real.sqrt d) * Real.sqrt d =
          4 / 10 ^ 12 * d * Real.sqrt d ^ 2 by ring, h.s2]; ring
lemma Par.hb5 : hb d N (κP d N) (DP N) ≤ 5 * κP d N := by
  have hd0 := h.d0
  have hq1 := (q1_le (N := N))
  have hκ := h.κpos
  have hD : (DP N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have := Nat.sqrt_le' N
      have : ((Nat.sqrt N : ℕ) : ℝ) ^ 2 ≤ N := by exact_mod_cast this
      linarith
    unfold DP; push_cast; linarith
  have h8D : (N : ℝ) ≤ 8 ^ DP N := by
    have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have h2 : ((N : ℕ) : ℝ) < ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
    exact h2.le.trans (sq_le_eight_pow (DP N))
  have h8pos : (0 : ℝ) < 8 ^ DP N := by positivity
  have h81 : (1 : ℝ) ≤ 8 ^ DP N := one_le_pow₀ (by norm_num)
  unfold hb
  have h1 : (d : ℝ) * DP N ≤ κP d N / 4 := by
    unfold κP
    have := mul_le_mul_of_nonneg_left hD hd0.le
    linarith
  have h2 : (κP d N + 2 * N * Real.sqrt d) / 8 ^ DP N ≤ κP d N + 2 * Real.sqrt d := by
    rw [div_le_iff₀ h8pos]
    have : κP d N ≤ κP d N * 8 ^ DP N := le_mul_of_one_le_right hκ.le h81
    have : 2 * N * Real.sqrt d ≤ 2 * Real.sqrt d * 8 ^ DP N := by
      have := mul_le_mul_of_nonneg_left h8D (by positivity : (0:ℝ) ≤ 2 * Real.sqrt d)
      linarith
    linarith
  have h3 : 4 * Real.sqrt d ≤ κP d N / 2 := by
    unfold κP
    have : 8 * Real.sqrt d ≤ 8 * d * Real.sqrt ((N : ℝ) + 1) := by
      have := mul_le_mul h.sd hq1 (by norm_num) hd0.le
      linarith
    linarith
  have : 2 * (κP d N + 2 * N * Real.sqrt d) / 8 ^ DP N =
      2 * ((κP d N + 2 * N * Real.sqrt d) / 8 ^ DP N) := by ring
  rw [this]; linarith
lemma Par.hb0 : 0 ≤ hb d N (κP d N) (DP N) := by
  have := h.κpos; unfold hb; positivity

lemma Par.R1 : 20 * vP d η * d * (κP d N + 2 * N * Real.sqrt d) ≤ 1 := by
  have : 20 * vP d η * d * (κP d N + 2 * N * Real.sqrt d) =
      20 * (vP d η * d * κP d N) + 40 * (vP d η * d * N * Real.sqrt d) := by ring
  rw [this, h.vdk]; have := h.e; have := h.vdNs; linarith
lemma Par.R2 : vP d η * d * hb d N (κP d N) (DP N) ≤ 1 := by
  have hv : 0 ≤ vP d η * d := by have := h.d0; unfold vP; positivity
  calc vP d η * d * hb d N (κP d N) (DP N) ≤ vP d η * d * (5 * κP d N) :=
        mul_le_mul_of_nonneg_left h.hb5 hv
    _ = 5 * (vP d η * d * κP d N) := by ring
    _ ≤ 1 := by rw [h.vdk]; have := h.e; linarith
lemma Par.R3 :
    (N : ℝ) * (vP d η ^ 2 * d * hb d N (κP d N) (DP N) ^ 2) *
      (1 + vP d η ^ 2 * d * hb d N (κP d N) (DP N) ^ 2) ^ N / (1 / 40) ^ 2 ≤ 1 / 64 := by
  have hd0 := h.d0
  set sv := vP d η ^ 2 * d * hb d N (κP d N) (DP N) ^ 2 with hsv
  have hsv0 : 0 ≤ sv := by rw [hsv]; positivity
  set e := η ^ 2 * Real.sqrt ((N : ℝ) + 1) / d with he
  have hsv1 : sv ≤ 25 * (vP d η * d * κP d N) ^ 2 / d := by
    rw [hsv, le_div_iff₀ hd0]
    have : hb d N (κP d N) (DP N) ^ 2 ≤ (5 * κP d N) ^ 2 := pow_le_pow_left₀ h.hb0 h.hb5 2
    calc vP d η ^ 2 * d * hb d N (κP d N) (DP N) ^ 2 * d ≤ vP d η ^ 2 * d * (5 * κP d N) ^ 2 * d := by
          gcongr
      _ = 25 * (vP d η * d * κP d N) ^ 2 := by ring
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : e ^ 2 * N / d ≤ 2 / 10 ^ 12 := by
    have : e ^ 2 * N / d = (η ^ 2 * N) * (η ^ 2 * N + η ^ 2) / d ^ 3 := by
      rw [he, div_pow, mul_pow, (q2_eq (N := N))]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have hA : η ^ 2 * N + η ^ 2 ≤ 1 / 10 ^ 12 * d * Real.sqrt d + 1 := by
      have := h.ηN; have := h.η2; linarith
    have hB : 0 ≤ η ^ 2 * N := by positivity
    have hsd2 : Real.sqrt d ≤ (d : ℝ) ^ 2 := by have := h.sd; have := h.dR; nlinarith
    calc η ^ 2 * N * (η ^ 2 * N + η ^ 2)
        ≤ (1 / 10 ^ 12 * d * Real.sqrt d) * (1 / 10 ^ 12 * d * Real.sqrt d + 1) :=
          mul_le_mul h.ηN hA (by positivity) (by positivity)
      _ = 1 / 10 ^ 24 * d ^ 2 * Real.sqrt d ^ 2 + 1 / 10 ^ 12 * d * Real.sqrt d := by ring
      _ ≤ 2 / 10 ^ 12 * d ^ 3 := by
          rw [h.s2]
          have a1 : 1 / 10 ^ 12 * (d : ℝ) * Real.sqrt d ≤ 1 / 10 ^ 12 * d * d ^ 2 :=
            mul_le_mul_of_nonneg_left hsd2 (by positivity)
          have a2 : 1 / 10 ^ 24 * (d : ℝ) ^ 2 * d ≤ 1 / 10 ^ 12 * d ^ 3 := by
            have : (0:ℝ) ≤ d ^ 3 := by positivity
            nlinarith
          nlinarith
  have hNsv : N * sv ≤ 51200 / 10 ^ 12 := by
    have h1 : (N : ℝ) * sv ≤ 25600 * (e ^ 2 * N / d) := by
      calc (N : ℝ) * sv ≤ N * (25 * (vP d η * d * κP d N) ^ 2 / d) :=
            mul_le_mul_of_nonneg_left hsv1 hNR
        _ = 25600 * (e ^ 2 * N / d) := by rw [h.vdk]; ring
    linarith
  have hexp : (1 + sv) ^ N ≤ 3 := by
    calc (1 + sv) ^ N ≤ (Real.exp sv) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp sv]) N
      _ = Real.exp (N * sv) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  calc (N : ℝ) * sv * (1 + sv) ^ N / (1 / 40) ^ 2 = 1600 * (N * sv) * (1 + sv) ^ N := by ring
    _ ≤ 1600 * (51200 / 10 ^ 12) * 3 := by
        have : 0 ≤ (N : ℝ) * sv := by positivity
        have : 0 ≤ (1 + sv) ^ N := by positivity
        nlinarith
    _ ≤ 1 / 64 := by norm_num
lemma Par.R4 : (N : ℝ) * (d : ℝ) ^ 2 / κP d N ^ 2 ≤ 1 / 64 := by
  have hd0 := h.d0
  have := h.κpos
  rw [div_le_iff₀ (by positivity)]
  unfold κP
  rw [mul_pow, mul_pow, (q2_eq (N := N))]
  have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  nlinarith
lemma Par.R5 : 8 * vP d η * d * (N + κP d N) ≤ 1 := by
  have h1 : vP d η * d * N ≤ 4 / 10 ^ 12 := by
    have a := h.vdNs
    have : vP d η * d * N ≤ vP d η * d * N * Real.sqrt d := by
      have : 0 ≤ vP d η * d * N := by have := h.d0; unfold vP; positivity
      have := h.s10
      nlinarith
    linarith
  have : 8 * vP d η * d * (N + κP d N) = 8 * (vP d η * d * N) + 8 * (vP d η * d * κP d N) := by
    ring
  rw [this, h.vdk]; have := h.e; linarith
lemma Par.R6 : 4 * vP d η * κP d N ^ 2 + 2 * vP d η * (d : ℝ) ^ 2 * N ≤ d / 4 := by
  have hd0 := h.d0
  have h1 : 4 * vP d η * κP d N ^ 2 = 1024 * (η ^ 2 * N + η ^ 2) / d := by
    unfold vP κP; rw [mul_pow, mul_pow, (q2_eq (N := N))]; field_simp; ring
  have h2 : 2 * vP d η * (d : ℝ) ^ 2 * N = 8 * (η ^ 2 * N) / d := by
    unfold vP; field_simp; ring
  rw [h1, h2, ← add_div, div_le_div_iff₀ hd0 (by norm_num)]
  have a1 := h.ηN; have a2 := h.η2; have a3 := h.s2; have a4 := h.s10
  have : (0:ℝ) ≤ η ^ 2 * N := by have := h.hη; positivity
  nlinarith
lemma Par.R8 (C : ℝ) (hC : 0 < C) (hη1 : η ≤ 1 / (4 * C)) :
    C * Real.sqrt (d * vP d η) ≤ 1 / (2 * d) := by
  have hd0 := h.d0
  have hη := h.hη
  have : Real.sqrt (d * vP d η) = 2 * η / d := by
    rw [show (d : ℝ) * vP d η = (2 * η / d) ^ 2 by unfold vP; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [this]
  have : C * η ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hη1; linarith
  rw [show C * (2 * η / d) = 2 * (C * η) / d by ring, div_le_div_iff₀ hd0 (by positivity)]
  nlinarith
lemma Par.R9 : η ^ 2 / d ≤ ((d : ℝ) ^ 2 - 1) * vP d η / 2 := by
  have hd0 := h.d0
  have := h.dR
  unfold vP
  rw [div_le_iff₀ hd0]
  field_simp
  have : (2 : ℝ) ≤ (d : ℝ) ^ 2 - 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg η) (by linarith : (0:ℝ) ≤ (d : ℝ) ^ 2 - 2)]
end


/-! ### Exponential estimates -/

lemma exp_quarter_small (d : ℕ) (hd : 100 ≤ d) : Real.exp (-((d : ℝ) / 4)) ≤ 1 / 182 := by
  have hdR : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 + (d : ℝ) / 8 ≤ Real.exp ((d : ℝ) / 8) := by linarith [Real.add_one_le_exp ((d : ℝ) / 8)]
  have h2 : Real.exp ((d : ℝ) / 4) = Real.exp ((d : ℝ) / 8) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (182 : ℝ) ≤ Real.exp ((d : ℝ) / 4) := by
    rw [h2]; nlinarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- AM–GM truncation estimate (replacing the Cauchy–Schwarz step in the proof of CLHL22
Theorem 6.3, p.14). -/
lemma trunc_est {α : Type*} [MeasurableSpace α] (π : Measure α) [IsFiniteMeasure π]
    (V : Set α) (hV : MeasurableSet V) (f : α → ℝ) (hf : Integrable f π)
    (hf2 : Integrable (fun θ => f θ ^ 2) π) (lam : ℝ) (hlam : 0 < lam) :
    |∫ θ in V, f θ ∂π| ≤ lam / 2 * π.real V + (∫ θ, f θ ^ 2 ∂π) / (2 * lam) := by
  have hpt : ∀ θ, |f θ| ≤ lam / 2 + f θ ^ 2 / (2 * lam) := fun θ => by
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|f θ| - lam), sq_abs (f θ)]
  calc |∫ θ in V, f θ ∂π| ≤ ∫ θ in V, |f θ| ∂π := by
        rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _)
    _ ≤ ∫ θ in V, (lam / 2 + f θ ^ 2 / (2 * lam)) ∂π :=
        setIntegral_mono_on hf.abs.integrableOn
          ((integrable_const _).add (hf2.div_const _)).integrableOn hV fun θ _ => hpt θ
    _ = lam / 2 * π.real V + (∫ θ in V, f θ ^ 2 ∂π) / (2 * lam) := by
        rw [integral_add (integrable_const _).integrableOn (hf2.div_const _).integrableOn,
          setIntegral_const, integral_div, smul_eq_mul, mul_comm]
    _ ≤ lam / 2 * π.real V + (∫ θ, f θ ^ 2 ∂π) / (2 * lam) := by
        have h := setIntegral_le_integral (s := V) hf2 (ae_of_all _ fun θ => sq_nonneg (f θ))
        have := div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2 * lam)
        linarith


/-! ### Le Cam bookkeeping -/

lemma swap_lemma {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (π : Measure α)
    [SFinite π] (μ : Measure β) [SFinite μ] (U : Set α) (hU : MeasurableSet U)
    (Λ : α → β → ℝ) (hΛ : Measurable (fun q : α × β => Λ q.1 q.2))
    (hnn : ∀ θ ∈ U, ∀ x, 0 ≤ Λ θ x) (hint : ∀ x, Integrable (fun θ => Λ θ x) π)
    (B : Set β) :
    ∫⁻ θ in U, ∫⁻ x in B, ENNReal.ofReal (Λ θ x) ∂μ ∂π =
      ∫⁻ x in B, ENNReal.ofReal (∫ θ in U, Λ θ x ∂π) ∂μ := by
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint x).integrableOn
      ((ae_restrict_iff' hU).2 (ae_of_all _ fun θ hθ => hnn θ hθ x))).symm
  · exact (ENNReal.measurable_ofReal.comp hΛ).aemeasurable

lemma lecam_real {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    (ℓ : β → ℝ) (hℓ : Integrable ℓ μ) (p : ℝ) (hp : ∫ x, ℓ x ∂μ = p) (A : Set β)
    (hA : MeasurableSet A) :
    ∫ x in A, ℓ x ∂μ ≤ p * μ.real A + ∫ x, max (p - ℓ x) 0 ∂μ := by
  have hφ : Integrable (fun x => max (p - ℓ x) 0) μ :=
    ((integrable_const p).sub hℓ).pos_part
  have hψ : Integrable (fun x => max (ℓ x - p) 0) μ := (hℓ.sub (integrable_const p)).pos_part
  have h1 : ∫ x in A, ℓ x ∂μ ≤ ∫ x in A, (p + max (ℓ x - p) 0) ∂μ :=
    setIntegral_mono_on hℓ.integrableOn ((integrable_const p).add hψ).integrableOn hA
      fun x _ => by have := le_max_left (ℓ x - p) 0; linarith
  have h2 : ∫ x in A, (p + max (ℓ x - p) 0) ∂μ = p * μ.real A + ∫ x in A, max (ℓ x - p) 0 ∂μ := by
    rw [integral_add (integrable_const p).integrableOn hψ.integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have h3 : ∫ x in A, max (ℓ x - p) 0 ∂μ ≤ ∫ x, max (ℓ x - p) 0 ∂μ :=
    setIntegral_le_integral hψ (ae_of_all _ fun x => le_max_right _ _)
  have h4 : ∫ x, max (ℓ x - p) 0 ∂μ = ∫ x, max (p - ℓ x) 0 ∂μ := by
    have : (fun x => max (ℓ x - p) 0) = fun x => (ℓ x - p) + max (p - ℓ x) 0 := by
      funext x
      rcases le_total (ℓ x) p with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hs : Integrable (fun x => ℓ x - p) μ := hℓ.sub (integrable_const p)
    rw [this, integral_add hs hφ, integral_sub hℓ (integrable_const p),
      hp, integral_const, probReal_univ, one_smul, sub_self, zero_add]
  linarith


lemma gaussDim_cast (d : ℕ) (hd : 1 ≤ d) : ((gaussDim d : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
  unfold gaussDim
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hd), Nat.cast_pow, Nat.cast_one]

/-- The truncation set `U` of the hard prior. -/
def Uset {d : ℕ} (E : Encoding d) (v : ℝ) : Set (Vec (gaussDim d)) :=
  {θ | opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ))} ∩ {θ | ((d : ℝ) ^ 2 - 1) * v / 2 < normSq θ}

lemma measurableSet_Uset {d : ℕ} (E : Encoding d) (v : ℝ) : MeasurableSet (Uset E v) :=
  (measurableSet_le (continuous_opNorm_pert E).measurable measurable_const).inter
    (measurableSet_lt measurable_const continuous_normSq.measurable)

/-- CLHL22 Lemma 6.2 in our normalization: the truncation event has tiny complement. -/
lemma prior_compl_le (C : ℝ) (hC : 0 < C)
    (hop : ∀ d : ℕ, 0 < d → ∀ (E : Encoding d) (v : ℝ), 0 < v →
      gaussianPrior (gaussDim d) v {θ | C * Real.sqrt ((d : ℝ) * v) < opNorm (perturbation E θ)} ≤
        ENNReal.ofReal (Real.exp (-(d : ℝ))))
    {d : ℕ} {η : ℝ} {N : ℕ} (hpar : Par d η N) (hη1 : η ≤ 1 / (4 * C)) (E : Encoding d) :
    gaussianPrior (gaussDim d) (vP d η) (Uset E (vP d η))ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-(d : ℝ))) := by
  have hd0 := hpar.d0
  have hdpos : 0 < d := by exact_mod_cast hd0
  have hv : 0 < vP d η := by have := hpar.hη; unfold vP; positivity
  have hm := gaussDim_cast d hdpos
  have hsub : (Uset E (vP d η))ᶜ ⊆
      {θ | C * Real.sqrt ((d : ℝ) * vP d η) < opNorm (perturbation E θ)} ∪
        {θ | normSq θ ≤ (gaussDim d : ℝ) * vP d η / 2} := by
    intro θ hθ
    simp only [Uset, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or,
      not_le, not_lt] at hθ
    rcases hθ with h | h
    · left; exact lt_of_le_of_lt (hpar.R8 C hC hη1) h
    · right; show normSq θ ≤ (gaussDim d : ℝ) * vP d η / 2; rw [hm]; exact h
  have h1 := hop d hdpos E (vP d η) hv
  have h2 := chi_square_lower_tail (gaussDim d) (vP d η) hv
  have h3 : Real.exp (-((gaussDim d : ℕ) : ℝ) / 16) ≤ Real.exp (-(d : ℝ)) := by
    rw [Real.exp_le_exp, hm]
    have := hpar.dR
    nlinarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ))) + ENNReal.ofReal (Real.exp (-(d : ℝ))) :=
        add_le_add h1 (h2.trans (ENNReal.ofReal_le_ofReal h3))
    _ = ENNReal.ofReal (2 * Real.exp (-(d : ℝ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf


/-- The contribution of the complement of `U` to the likelihood is small on the good event
(truncation step in the proof of CLHL22 Theorem 6.3, p.14, via AM–GM and Claim 6.11). -/
lemma trunc_small {d : ℕ} {η : ℝ} {N : ℕ} (hpar : Par d η N) (E : Encoding d)
    (hUc : gaussianPrior (gaussDim d) (vP d η) (Uset E (vP d η))ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-(d : ℝ))))
    (z : ℕ → Vec (gaussDim d)) (hz : ∀ i, ((1 : Op d) + perturbation E (z i)).PosSemidef)
    (hK : normSq (∑ i ∈ Finset.range N, z i) ≤ κP d N ^ 2) :
    |∫ θ in (Uset E (vP d η))ᶜ, ∏ i ∈ Finset.range N, (1 + dot (z i) θ)
        ∂gaussianPrior (gaussDim d) (vP d η)| ≤ 1 / 40 := by
  have hd0 := hpar.d0
  have hdpos : 0 < d := by exact_mod_cast hd0
  have hv : 0 < vP d η := by have := hpar.hη; unfold vP; positivity
  set π := gaussianPrior (gaussDim d) (vP d η)
  have hf := integrable_prod_pow (m := gaussDim d) (vP d η) z (Finset.range N) 1
  simp only [pow_one] at hf
  have hf2 := integrable_prod_pow (m := gaussDim d) (vP d η) z (Finset.range N) 2
  have hlam : 0 < Real.exp ((d : ℝ) / 2) := Real.exp_pos _
  have h1 := trunc_est π _ (measurableSet_Uset E (vP d η)).compl _ hf hf2 _ hlam
  have h2 := squared_likelihood_bound hdpos E (vP d η) (κP d N) hv hpar.κpos.le (Finset.range N) z
    (fun i _ => hz i) hK (by rw [Finset.card_range]; exact hpar.R5)
  rw [Finset.card_range] at h2
  have h3 : Real.exp (4 * vP d η * κP d N ^ 2 + 2 * vP d η * (d : ℝ) ^ 2 * N) ≤
      Real.exp ((d : ℝ) / 4) := Real.exp_le_exp.2 hpar.R6
  have h4 : π.real (Uset E (vP d η))ᶜ ≤ 2 * Real.exp (-(d : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hUc
  have h5 := exp_quarter_small d hpar.hd
  have e1 : Real.exp ((d : ℝ) / 2) / 2 * (2 * Real.exp (-(d : ℝ))) = Real.exp (-((d : ℝ) / 2)) := by
    have : Real.exp ((d : ℝ) / 2) / 2 * (2 * Real.exp (-(d : ℝ))) =
        Real.exp ((d : ℝ) / 2) * Real.exp (-(d : ℝ)) := by ring
    rw [this, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((d : ℝ) / 4) / (2 * Real.exp ((d : ℝ) / 2)) =
      Real.exp (-((d : ℝ) / 4)) / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), mul_comm 2, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have e3 : Real.exp (-((d : ℝ) / 2)) ≤ Real.exp (-((d : ℝ) / 4)) :=
    Real.exp_le_exp.2 (by linarith)
  calc _ ≤ _ := h1
    _ ≤ Real.exp ((d : ℝ) / 2) / 2 * (2 * Real.exp (-(d : ℝ))) +
          Real.exp ((d : ℝ) / 4) / (2 * Real.exp ((d : ℝ) / 2)) := by
        gcongr
        exact h2.trans h3
    _ ≤ 1 / 40 := by rw [e1, e2]; linarith


lemma half_le_prior_U {d : ℕ} {η : ℝ} {N : ℕ} (hpar : Par d η N) (E : Encoding d)
    (hUc : gaussianPrior (gaussDim d) (vP d η) (Uset E (vP d η))ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-(d : ℝ)))) :
    1 / 2 ≤ (gaussianPrior (gaussDim d) (vP d η)).real (Uset E (vP d η)) := by
  have h4 : (gaussianPrior (gaussDim d) (vP d η)).real (Uset E (vP d η))ᶜ ≤
      2 * Real.exp (-(d : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hUc
  rw [probReal_compl_eq_one_sub (measurableSet_Uset E _)] at h4
  have h5 := exp_quarter_small d hpar.hd
  have h6 : Real.exp (-(d : ℝ)) ≤ Real.exp (-((d : ℝ) / 4)) :=
    Real.exp_le_exp.2 (by have := hpar.d0; linarith)
  linarith

set_option maxHeartbeats 400000 in
/-- Le Cam bound for the truncated mixture (CLHL22 Theorem 6.3 with `A = I`, p.14). -/
lemma main_bound {d : ℕ} {η : ℝ} {N : ℕ} (hpar : Par d η N) (E : Encoding d) (P : Protocol d)
    (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) [IsProbabilityMeasure μ]
    (a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d))
    (ham : ∀ t, Measurable (a t))
    (hadapt : ∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ()))
    (hpsd : ∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef)
    (hcent : ∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0)
    (hUc : gaussianPrior (gaussDim d) (vP d η) (Uset E (vP d η))ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-(d : ℝ))))
    (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) (hA : MeasurableSet A) :
    ∫⁻ θ in Uset E (vP d η), (∫⁻ h in A, ∏ t ∈ Finset.range N,
        ENNReal.ofReal (1 + dot (a t h) θ) ∂μ) ∂gaussianPrior (gaussDim d) (vP d η)
      ≤ gaussianPrior (gaussDim d) (vP d η) (Uset E (vP d η)) *
          (μ A + ENNReal.ofReal (1/4 : ℝ)) := by
  have hd0 := hpar.d0
  have hdpos : 0 < d := by exact_mod_cast hd0
  have hv : 0 < vP d η := by have := hpar.hη; unfold vP; positivity
  set v := vP d η with hvdef
  set U := Uset E v with hUdef
  have hU : MeasurableSet U := measurableSet_Uset E v
  set π := gaussianPrior (gaussDim d) v with hπdef
  set Λ : Vec (gaussDim d) → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ :=
    fun θ x => ∏ t ∈ Finset.range N, (1 + dot (a t x) θ) with hΛdef
  have hΛm : Measurable (fun q : Vec (gaussDim d) × (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) =>
      Λ q.1 q.2) :=
    Finset.measurable_prod _ fun t _ =>
      measurable_const.add (measurable_dot_comp ((ham t).comp measurable_snd) measurable_fst)
  have hΛnn : ∀ θ ∈ U, ∀ x, 0 ≤ Λ θ x := fun θ hθ x =>
    Finset.prod_nonneg fun t _ => one_add_dot_nonneg hdpos E _ _ (hpsd t x) hθ.1
  have hint : ∀ x, Integrable (fun θ => Λ θ x) π := fun x => by
    simpa using integrable_prod_pow (m := gaussDim d) v (fun t => a t x) (Finset.range N) 1
  have htilt : ∀ θ, ∫ x, Λ θ x ∂μ = 1 := fun θ => integral_tilt μ N a ham hadapt hpsd hcent θ
  have hΛμ : ∀ θ, Integrable (Λ θ) μ := fun θ =>
    Integrable.of_integral_ne_zero (by rw [htilt θ]; norm_num)
  set ℓ : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ := fun x => ∫ θ in U, Λ θ x ∂π with hℓdef
  have hswap := swap_lemma π μ U hU Λ hΛm hΛnn hint
  have hℓnn : ∀ x, 0 ≤ ℓ x := fun x => setIntegral_nonneg hU fun θ hθ => hΛnn θ hθ x
  have hΛm' : Measurable (fun q : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × Vec (gaussDim d) =>
      Λ q.2 q.1) := hΛm.comp measurable_swap
  have hℓm : Measurable ℓ :=
    (hΛm'.stronglyMeasurable.integral_prod_right' (ν := π.restrict U)).measurable
  have htot : ∫⁻ x, ENNReal.ofReal (ℓ x) ∂μ = π U := by
    have h := hswap Set.univ
    rw [Measure.restrict_univ] at h
    rw [← h]
    have : ∀ θ ∈ U, ∫⁻ x, ENNReal.ofReal (Λ θ x) ∂μ = 1 := fun θ hθ => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hΛμ θ) (ae_of_all _ (hΛnn θ hθ)), htilt θ,
        ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hU this]
    simp
  have hℓi : Integrable ℓ μ := by
    refine ⟨hℓm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hℓnn), htot]
    exact measure_lt_top _ _
  set p := π.real U with hpdef
  have hℓint : ∫ x, ℓ x ∂μ = p := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hℓnn) hℓm.aestronglyMeasurable, htot]
    rfl
  have hp : 1 / 2 ≤ p := half_le_prior_U hpar E hUc
  have hp1 : p ≤ 1 := measureReal_le_one
  -- the bad event
  set κ := κP d N with hκdef
  set Bad := (Gs κ a N)ᶜ ∪ (Gs κ a N ∩ {x | 1 / 40 < |Lf v a (Finset.range N) x - 1|})
    with hBaddef
  have hBadm : MeasurableSet Bad :=
    (measurableSet_Gs a ham κ N).compl.union ((measurableSet_Gs a ham κ N).inter
      (measurableSet_lt measurable_const ((measurable_Lf v a ham _).sub measurable_const).abs))
  have hBad : μ.real Bad ≤ 1 / 32 := by
    have hK := prob_bad_K μ N a ham hadapt hpsd hcent κ hpar.κpos
    have hL := prob_bad_L μ N a ham hadapt hpsd hcent v κ (DP N) hv.le hpar.κpos hpar.R1 hpar.R2
      (1 / 40) (by norm_num)
    have h : μ Bad ≤ ENNReal.ofReal (1 / 32) := by
      calc μ Bad ≤ μ (Gs κ a N)ᶜ + μ (Gs κ a N ∩ {x | 1 / 40 < |Lf v a (Finset.range N) x - 1|}) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 64) + ENNReal.ofReal (1 / 64) :=
            add_le_add (hK.trans (ENNReal.ofReal_le_ofReal hpar.R4))
              (hL.trans (ENNReal.ofReal_le_ofReal hpar.R3))
        _ = ENNReal.ofReal (1 / 32) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h
  have hpt : ∀ x, max (p - ℓ x) 0 ≤ Bad.indicator (fun _ => (1 : ℝ)) x + 1 / 20 := fun x => by
    by_cases hx : x ∈ Bad
    · rw [Set.indicator_of_mem hx]
      have := hℓnn x
      exact max_le (by linarith) (by norm_num)
    · rw [Set.indicator_of_notMem hx]
      have hG : x ∈ Gs κ a N := by
        by_contra hG; exact hx (Or.inl hG)
      have hL : |Lf v a (Finset.range N) x - 1| ≤ 1 / 40 := by
        by_contra hL; exact hx (Or.inr ⟨hG, lt_of_not_ge hL⟩)
      have hsplit := integral_add_compl hU (hint x)
      have hT := trunc_small hpar E hUc (fun t => a t x) (fun i => hpsd i x) (hG N le_rfl)
      have hLf : ∫ θ, Λ θ x ∂π = Lf v a (Finset.range N) x := rfl
      rw [hLf] at hsplit
      have e : ℓ x = Lf v a (Finset.range N) x - ∫ θ in Uᶜ, Λ θ x ∂π := by
        rw [← hsplit]; ring
      have h1 := (abs_le.1 hT).1
      have h2 := (abs_le.1 hL).1
      have : ∫ θ in Uᶜ, Λ θ x ∂π ≤ 1 / 40 := (abs_le.1 hT).2
      rw [e]
      exact max_le (by linarith) (by norm_num)
  have hφ : Integrable (fun x => max (p - ℓ x) 0) μ := ((integrable_const p).sub hℓi).pos_part
  have hmax : ∫ x, max (p - ℓ x) 0 ∂μ ≤ p / 4 := by
    have hi : Integrable (fun x => Bad.indicator (fun _ => (1 : ℝ)) x + 1 / 20) μ :=
      ((integrable_const (1 : ℝ)).indicator hBadm).add (integrable_const _)
    calc ∫ x, max (p - ℓ x) 0 ∂μ ≤ ∫ x, (Bad.indicator (fun _ => (1 : ℝ)) x + 1 / 20) ∂μ :=
          integral_mono hφ hi hpt
      _ = μ.real Bad + 1 / 20 := by
          rw [integral_add ((integrable_const (1 : ℝ)).indicator hBadm) (integrable_const _),
            integral_indicator hBadm, setIntegral_const, integral_const, probReal_univ]
          simp
      _ ≤ p / 4 := by linarith
  have hlc := lecam_real μ ℓ hℓi p hℓint A hA
  -- rewrite the left-hand side
  have hLHS : ∫⁻ θ in U, (∫⁻ h in A, ∏ t ∈ Finset.range N,
        ENNReal.ofReal (1 + dot (a t h) θ) ∂μ) ∂π =
      ENNReal.ofReal (∫ x in A, ℓ x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hℓi.integrableOn (ae_of_all _ hℓnn), ← hswap A]
    refine setLIntegral_congr_fun hU fun θ hθ => lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_prod_of_nonneg fun t _ =>
      one_add_dot_nonneg hdpos E _ _ (hpsd t x) hθ.1).symm
  have hRHS : π U * (μ A + ENNReal.ofReal (1/4 : ℝ)) =
      ENNReal.ofReal (p * (μ.real A + 1 / 4)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add measureReal_nonneg (by norm_num),
      hpdef, Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hLHS, hRHS]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end AuxMLC

open AuxMLC in
theorem solution : ∃ (c η₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < η₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ N : ℕ, (N : ℝ) < c * ((d : ℝ) * Real.sqrt d / η^2) →
  ∀ (E : Encoding d) (P : Protocol d) (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))),
    IsProbabilityMeasure μ →
  ∀ a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d),
    (∀ t, Measurable (a t)) →
    (∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ())) →
    (∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef) →
    (∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0) →
    ∃ (v : ℝ) (U : Set (Vec (gaussDim d))), 0 < v ∧ MeasurableSet U ∧
      (∀ θ ∈ U, opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ)) ∧ η^2 / (d : ℝ) < normSq θ) ∧
      0 < gaussianPrior (gaussDim d) v U ∧
      ∀ A, MeasurableSet A →
        ∫⁻ θ in U, (∫⁻ h in A, ∏ t ∈ Finset.range N, ENNReal.ofReal (1 + dot (a t h) θ) ∂μ)
            ∂gaussianPrior (gaussDim d) v
          ≤ gaussianPrior (gaussDim d) v U * (μ A + ENNReal.ofReal (1/4 : ℝ)) := by
  obtain ⟨C, hC, hop⟩ := gue_opnorm_tail
  refine ⟨1 / 10 ^ 12, min (1 / (4 * C)) (1 / 10 ^ 4), 100, by norm_num, by positivity,
    by norm_num, ?_⟩
  intro d hd η hη hηle N hN E P μ hμ a ham hadapt hpsd hcent
  have := hμ
  have hpar : Par d η N := ⟨hd, hη, hηle.trans (min_le_right _ _), hN⟩
  have hUc := prior_compl_le C hC hop hpar (hηle.trans (min_le_left _ _)) E
  have hv : 0 < vP d η := by unfold vP; have := hpar.d0; positivity
  refine ⟨vP d η, Uset E (vP d η), hv, measurableSet_Uset E _,
    fun θ hθ => ⟨hθ.1, lt_of_le_of_lt hpar.R9 hθ.2⟩, ?_,
    fun A hA => main_bound hpar E P μ a ham hadapt hpsd hcent hUc A hA⟩
  have hp := half_le_prior_U hpar E hUc
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [Measure.real, h0] at hp
  norm_num at hp

