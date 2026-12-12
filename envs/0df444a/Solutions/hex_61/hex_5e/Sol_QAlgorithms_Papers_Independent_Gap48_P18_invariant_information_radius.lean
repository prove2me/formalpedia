-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.invariant_information_radius
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:24:58.403115+00:00
-- url     : https://prove2.me/submissions/1d81ae34-1650-4f50-9d00-a72a9106d46b

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Theorems.hex_ca.hex_86.Thm_SimpleSSA_Monotone_eq_4
import Theorems.hex_0c.hex_ad.Thm_QAlgorithms_Papers_Independent_Gap48_P45_extendedRelativeEntropy_monotone_of_finite_ssa
import Theorems.hex_dd.hex_72.Thm_BosonicLearn_density_tendsto_of_entrywise

/-!
The regularization, finite-dimensional data processing, and square-root factorization
arguments are adapted from the accepted proof of `extendedRelativeEntropy_monotone_of_finite_ssa`.
The nuclear expansion estimates are adapted from `BosonicLearn.density_tendsto_of_entrywise`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
section MainPart

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory

open scoped BigOperators ENNReal ComplexConjugate Topology

attribute [local instance] Classical.propDecidable Classical.decEq

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

namespace RadiusPositiveArrays

open QAlgorithms.Papers.Independent.Gap48.P45
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsTraceClass IsDensity IsTraceClassChannel traceSize NuclearExpansion tensorApply)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel)
open QAlgorithms.Papers.Independent.Frontier18.P07 (extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Frontier18.P18 (ReversibleOn boundedOperator operatorCoeff conjugateCoeff)

section GSC
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
instance (priority := 10000) gsc0 : Algebra ℝ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc1 : Algebra ℂ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc2 : StarRing (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc3 : PartialOrder (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc4 : StarOrderedRing (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc5 : NonUnitalRing (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc6 : Ring (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc7 : Module ℝ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc8 : TopologicalSpace (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc9 : NonnegSpectrumClass ℝ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc10 : CStarAlgebra (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc11 : Module ℂ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc12 : Semiring (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc13 : NormedRing (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc14 : NormedAlgebra ℂ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc15 : CStarRing (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc16 : StarModule ℂ (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc17 : T2Space (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc18 : CompleteSpace (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc19 : NonUnitalSemiring (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc20 : IsScalarTower ℝ (E →L[ℂ] E) (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc21 : SMulCommClass ℝ (E →L[ℂ] E) (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc22 : AddMonoidWithOne (E →L[ℂ] E) := inferInstance
instance (priority := 10000) gsc23 : NormedAddCommGroup (E →L[ℂ] F) := inferInstance
instance (priority := 10000) gsc24 : Module ℂ (E →L[ℂ] F) := inferInstance
instance (priority := 10000) gsc25 : NormedSpace ℂ (E →L[ℂ] F) := inferInstance
instance (priority := 10000) gsc26 : AddCommGroup (E →L[ℂ] F) := inferInstance
instance (priority := 10000) gsc27 : TopologicalSpace (E →L[ℂ] F) := inferInstance
instance (priority := 10000) gsc28 : CompleteSpace (E →L[ℂ] F) := inferInstance
end GSC

/-! Shortcut instances for `Hilbert T = lp (fun _ => ℂ) 2` (speed: TC search on lp is slow). -/
instance (priority := 10000) hsc0 (T : Type) : NormedAddCommGroup (Hilbert T) := inferInstance
instance (priority := 10000) hsc1 (T : Type) : SeminormedAddCommGroup (Hilbert T) := inferInstance
instance (priority := 10000) hsc2 (T : Type) : PseudoMetricSpace (Hilbert T) := inferInstance
instance (priority := 10000) hsc3 (T : Type) : MetricSpace (Hilbert T) := inferInstance
instance (priority := 10000) hsc4 (T : Type) : TopologicalSpace (Hilbert T) := inferInstance
instance (priority := 10000) hsc5 (T : Type) : UniformSpace (Hilbert T) := inferInstance
instance (priority := 10000) hsc6 (T : Type) : AddCommGroup (Hilbert T) := inferInstance
instance (priority := 10000) hsc7 (T : Type) : AddCommMonoid (Hilbert T) := inferInstance
instance (priority := 10000) hsc8 (T : Type) : AddMonoid (Hilbert T) := inferInstance
instance (priority := 10000) hsc9 (T : Type) : AddZeroClass (Hilbert T) := inferInstance
instance (priority := 10000) hsc10 (T : Type) : AddGroup (Hilbert T) := inferInstance
instance (priority := 10000) hsc11 (T : Type) : Zero (Hilbert T) := inferInstance
instance (priority := 10000) hsc12 (T : Type) : Add (Hilbert T) := inferInstance
instance (priority := 10000) hsc13 (T : Type) : Neg (Hilbert T) := inferInstance
instance (priority := 10000) hsc14 (T : Type) : Sub (Hilbert T) := inferInstance
instance (priority := 10000) hsc15 (T : Type) : Norm (Hilbert T) := inferInstance
instance (priority := 10000) hsc16 (T : Type) : IsTopologicalAddGroup (Hilbert T) := inferInstance
instance (priority := 10000) hsc17 (T : Type) : ContinuousAdd (Hilbert T) := inferInstance
instance (priority := 10000) hsc18 (T : Type) : CompleteSpace (Hilbert T) := inferInstance
instance (priority := 10000) hsc19 (T : Type) : Module ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc20 (T : Type) : NormedSpace ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc21 (T : Type) : InnerProductSpace ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc22 (T : Type) : SMul ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc23 (T : Type) : ContinuousSMul ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc24 (T : Type) : ContinuousConstSMul ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc25 (T : Type) : DistribMulAction ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc26 (T : Type) : MulAction ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc27 (T : Type) : SMulWithZero ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc28 (T : Type) : MulActionWithZero ℂ (Hilbert T) := inferInstance
instance (priority := 10000) hsc29 (T : Type) : IsBoundedSMul ℂ (Hilbert T) := inferInstance

lemma norm_coord_le {T : Type} (x : Hilbert T) (t : T) : ‖x t‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x t

lemma traceSize_le_of_countable {T ι : Type} [Countable ι] {Y : Matrix T T ℂ}
    (u v : ι → Hilbert T) (hs : Summable (fun i => ‖u i‖ * ‖v i‖))
    (hY : ∀ a b, HasSum (fun i => u i a * star (v i b)) (Y a b)) :
    IsTraceClass Y ∧ traceSize Y ≤ ENNReal.ofReal (∑' i, ‖u i‖ * ‖v i‖) := by
  let _ : Encodable ι := Encodable.ofCountable ι
  let L : ℕ → Hilbert T := fun m => match Encodable.decode₂ ι m with
    | some i => u i
    | none => 0
  let R : ℕ → Hilbert T := fun m => match Encodable.decode₂ ι m with
    | some i => v i
    | none => 0
  have hL : ∀ i, L (Encodable.encode i) = u i := fun i => by simp [L, Encodable.encodek₂]
  have hR : ∀ i, R (Encodable.encode i) = v i := fun i => by simp [R, Encodable.encodek₂]
  have hout : ∀ m, m ∉ Set.range (Encodable.encode (α := ι)) → L m = 0 ∧ R m = 0 := by
    intro m hm
    have h0 : Encodable.decode₂ ι m = none := by
      rcases h : Encodable.decode₂ ι m with _ | i
      · rfl
      · exact absurd ⟨i, Encodable.decode₂_eq_some.mp h⟩ hm
    simp [L, R, h0]
  have hinj : Function.Injective (Encodable.encode (α := ι)) := Encodable.encode_injective
  have hsN : HasSum (fun m => ‖L m‖ * ‖R m‖) (∑' i, ‖u i‖ * ‖v i‖) := by
    refine (hinj.hasSum_iff (fun m hm => by simp [(hout m hm).1])).mp ?_
    have h1 : ((fun m => ‖L m‖ * ‖R m‖) ∘ Encodable.encode) = fun i => ‖u i‖ * ‖v i‖ := by
      funext i; simp only [Function.comp, hL, hR]
    rw [h1]; exact hs.hasSum
  have hcoef : ∀ a b, HasSum (fun m => L m a * star (R m b)) (Y a b) := by
    intro a b
    refine (hinj.hasSum_iff (fun m hm => by simp [(hout m hm).1])).mp ?_
    have h1 : ((fun m => L m a * star (R m b)) ∘ Encodable.encode) =
        fun i => u i a * star (v i b) := by
      funext i; simp only [Function.comp, hL, hR]
    rw [h1]; exact hY a b
  let e : NuclearExpansion Y := ⟨L, R, hsN.summable, fun a b => (hcoef a b).tsum_eq.symm⟩
  refine ⟨⟨e⟩, ?_⟩
  unfold traceSize
  refine (iInf_le _ e).trans (le_of_eq ?_)
  congr 1
  exact hsN.tsum_eq

lemma memℓp_two_iff' {T : Type} (f : T → ℂ) : Memℓp f 2 ↔ Summable (fun t => ‖f t‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp

lemma hasSum_normSq {T : Type} (x : Hilbert T) : HasSum (fun t => ‖x t‖ ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) x
  simpa using this

/-- Reindex a Hilbert vector along an equivalence of labels. -/

lemma psr_eq_sqrt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : 0 ≤ A) :
    QAlgorithms.Papers.Independent.Next46.P31.positiveSquareRoot A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc, cfc_real_eq_complex Real.sqrt hA.isSelfAdjoint]
  rfl

/-- The standard basis vector. -/
def bvec {T : Type} (k : T) : Hilbert T := lp.single 2 k (1 : ℂ)

lemma inner_bvec_left {T : Type} (k : T) (x : Hilbert T) : inner ℂ (bvec k) x = x k := by
  simp [bvec, lp.inner_single_left]

lemma coord_eq_inner {T : Type} (x : Hilbert T) (k : T) : x k = inner ℂ (bvec k) x :=
  (inner_bvec_left k x).symm

lemma sa_swap {T : Type} {t : Hilbert T →L[ℂ] Hilbert T} (ht : ContinuousLinearMap.adjoint t = t)
    (x y : Hilbert T) : inner ℂ x (t y) = inner ℂ (t x) y := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ht]

open QAlgorithms.Papers.Independent.Next46.P31 (positiveSquareRoot) in
lemma psr_facts {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P) :
    ContinuousLinearMap.adjoint (positiveSquareRoot P) = positiveSquareRoot P ∧
      positiveSquareRoot P * positiveSquareRoot P = P := by
  rw [psr_eq_sqrt P hP]
  exact ⟨(CFC.sqrt_nonneg P).isSelfAdjoint.adjoint_eq, CFC.sqrt_mul_sqrt_self P hP⟩

lemma sa_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t P : E →L[ℂ] E} (ht : ContinuousLinearMap.adjoint t = t) (htt : t * t = P) (x : E) :
    ‖t x‖ ^ 2 = (inner ℂ x (P x)).re := by
  rw [← htt, @norm_sq_eq_re_inner ℂ]
  change RCLike.re (inner ℂ (t x) (t x)) = (inner ℂ x (t (t x))).re
  have h := ContinuousLinearMap.adjoint_inner_left t x (t x)
  rw [ht] at h
  rw [← h, ← inner_conj_symm, RCLike.conj_re]
  rfl

lemma hasSum_basis {I : Type} (x : Hilbert I) :
    HasSum (fun j => x j • (lp.single 2 j (1 : ℂ) : Hilbert I)) x := by
  have h := lp.hasSum_single (E := fun _ : I => ℂ) (p := 2) (by simp) x
  have e : (fun j => x j • (lp.single 2 j (1 : ℂ) : Hilbert I)) = fun j => lp.single 2 j (x j) := by
    funext j; rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [e]; exact h

lemma operatorCoeff_apply {I L : Type} (A : Hilbert I →L[ℂ] Hilbert L) (i : L) (j : I) :
    operatorCoeff A i j = (A (lp.single 2 j 1)) i := by
  simp only [operatorCoeff]

lemma inner_single_right' {I : Type} (v : Hilbert I) (j : I) :
    inner ℂ v (lp.single 2 j (1 : ℂ) : Hilbert I) = star (v j) := by
  rw [lp.inner_single_right]
  simp [mul_comm]

/-! ## Part C: Cauchy-Schwarz on coordinates and the trace formula -/
lemma form_eq {T ι : Type} (S : Hilbert T →L[ℂ] Hilbert T) (s : Finset ι) (σ : ι → T)
    (w : ι → ℂ) :
    ∑ p ∈ s, ∑ q ∈ s, star (w p) * operatorCoeff S (σ p) (σ q) * w q =
      inner ℂ (∑ p ∈ s, w p • (lp.single 2 (σ p) (1:ℂ) : Hilbert T))
        (S (∑ q ∈ s, w q • (lp.single 2 (σ q) (1:ℂ) : Hilbert T))) := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, inner_smul_left, inner_smul_right, operatorCoeff_apply, lp.inner_single_left]
  simp
  ring

def PSDForms {T : Type} (X : Matrix T T ℂ) : Prop :=
  ∀ (s : Finset T) (z : T → ℂ), (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re

lemma psd_diag {T : Type} {M : Matrix T T ℂ} (hM : PSDForms M) (i : T) :
    (M i i).im = 0 ∧ 0 ≤ (M i i).re := by
  have := hM {i} (fun _ => 1)
  simpa using this

lemma psd_pair {T : Type} {M : Matrix T T ℂ} (hM : PSDForms M) {i j : T} (hij : i ≠ j) (a b : ℂ) :
    (star a * M i i * a + star a * M i j * b + (star b * M j i * a + star b * M j j * b)).im = 0 ∧
    0 ≤ (star a * M i i * a + star a * M i j * b + (star b * M j i * a + star b * M j j * b)).re := by
  have h := hM {i, j} (fun k => if k = i then a else b)
  simp only [Finset.sum_pair hij, if_pos rfl, if_neg hij.symm] at h
  exact h

lemma psd_herm {T : Type} {M : Matrix T T ℂ} (hM : PSDForms M) (i j : T) : M j i = star (M i j) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨h1, _⟩ := psd_diag hM i
    exact (Complex.conj_eq_iff_im.mpr h1).symm
  obtain ⟨h1, _⟩ := psd_pair hM hij 1 1
  obtain ⟨h2, _⟩ := psd_pair hM hij 1 Complex.I
  obtain ⟨hi, _⟩ := psd_diag hM i
  obtain ⟨hj, _⟩ := psd_diag hM j
  simp only [star_one, one_mul, mul_one, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.star_def, Complex.conj_I, Complex.neg_re, Complex.neg_im,
    Complex.mul_re] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]; linarith
  · simp only [Complex.star_def, Complex.conj_im]; linarith

lemma psd_cs {T : Type} {M : Matrix T T ℂ} (hM : PSDForms M) (i j : T) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  obtain ⟨hi, ha0⟩ := psd_diag hM i
  obtain ⟨hj, hd0⟩ := psd_diag hM j
  have hai : M i i = ((M i i).re : ℂ) := Complex.ext (by simp) (by simp [hi])
  have hdj : M j j = ((M j j).re : ℂ) := Complex.ext (by simp) (by simp [hj])
  by_cases hij : i = j
  · subst hij
    rw [hai, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [sq]
  set b := M i j with hb
  set a := (M i i).re
  set d := (M j j).re
  set N := ‖b‖ ^ 2 with hN
  have hH : M j i = star b := psd_herm hM i j
  have hbN : b * star b = ((N : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hN]
  have key : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * t * N + d * N := by
    intro t
    obtain ⟨_, h⟩ := psd_pair hM hij (t : ℂ) (- star b)
    rw [hH, hai, hdj] at h
    have hE : star (t : ℂ) * (a : ℂ) * (t : ℂ) + star (t : ℂ) * b * -star b +
        (star (-star b) * star b * (t : ℂ) + star (-star b) * (d : ℂ) * -star b) =
        (((a * t ^ 2 - 2 * t * N + d * N : ℝ)) : ℂ) := by
      have hst : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      rw [hst, star_neg, star_star]
      push_cast
      linear_combination ((d : ℂ) - 2 * (t : ℂ)) * hbN
    rw [hE, Complex.ofReal_re] at h
    exact h
  have hN0 : 0 ≤ N := sq_nonneg _
  show N ≤ a * d
  rcases lt_or_eq_of_le hd0 with hdpos | hd00
  · have := key d
    by_contra hc
    push Not at hc
    nlinarith
  · rw [← hd00, mul_zero]
    by_contra hc
    push Not at hc
    set t := N / (a + 1) with ht
    have ha1 : 0 < a + 1 := by linarith
    have htp : 0 < t := div_pos hc ha1
    have htN : t * (a + 1) = N := by rw [ht]; field_simp
    have hk := key t
    rw [← hd00, ← htN] at hk
    nlinarith [mul_pos htp htp]

lemma psd_op {T : Type} {M : Matrix T T ℂ} (hM : PSDForms M) (hd : Summable (fun i => (M i i).re)) :
    ∃ A : Hilbert T →L[ℂ] Hilbert T, operatorCoeff A = M := by
  set τ := ∑' j, (M j j).re with hτdef
  have hdn : ∀ j, 0 ≤ (M j j).re := fun j => (psd_diag hM j).2
  have hτ : 0 ≤ τ := tsum_nonneg hdn
  have hrow : ∀ i, Memℓp (fun j => M j i) 2 := by
    intro i
    rw [memℓp_two_iff']
    exact Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => psd_cs hM j i) (hd.mul_right _)
  let r : T → Hilbert T := fun i => ⟨fun j => M j i, hrow i⟩
  have hr : ∀ i, ‖r i‖ ^ 2 ≤ (M i i).re * τ := by
    intro i
    rw [← (hasSum_normSq (r i)).tsum_eq]
    calc ∑' j, ‖(r i) j‖ ^ 2 ≤ ∑' j, (M j j).re * (M i i).re :=
          Summable.tsum_le_tsum (fun j => psd_cs hM j i) (hasSum_normSq (r i)).summable (hd.mul_right _)
      _ = (M i i).re * τ := by rw [tsum_mul_right]; ring
  have hcoord : ∀ (x : Hilbert T) (i : T), ‖inner ℂ (r i) x‖ ^ 2 ≤ (M i i).re * τ * ‖x‖ ^ 2 := by
    intro x i
    calc ‖inner ℂ (r i) x‖ ^ 2 ≤ (‖r i‖ * ‖x‖) ^ 2 := by
          gcongr; exact norm_inner_le_norm _ _
      _ = ‖r i‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ (M i i).re * τ * ‖x‖ ^ 2 := by gcongr; exact hr i
  have hmem : ∀ x : Hilbert T, Memℓp (fun i => inner ℂ (r i) x) 2 := by
    intro x
    rw [memℓp_two_iff']
    exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) (hcoord x) ((hd.mul_right τ).mul_right _)
  let f : Hilbert T →ₗ[ℂ] Hilbert T :=
    { toFun := fun x => ⟨fun i => inner ℂ (r i) x, hmem x⟩
      map_add' := fun x y => lp.ext (funext fun i => by
        show inner ℂ (r i) (x + y) = inner ℂ (r i) x + inner ℂ (r i) y
        exact inner_add_right _ _ _)
      map_smul' := fun c x => lp.ext (funext fun i => by
        show inner ℂ (r i) (c • x) = c • inner ℂ (r i) x
        rw [inner_smul_right, smul_eq_mul]) }
  have hfx : ∀ x i, (f x) i = inner ℂ (r i) x := fun _ _ => rfl
  have hbound : ∀ x, ‖f x‖ ≤ τ * ‖x‖ := by
    intro x
    have h1 : ‖f x‖ ^ 2 ≤ (τ * ‖x‖) ^ 2 := by
      rw [← (hasSum_normSq (f x)).tsum_eq]
      calc ∑' i, ‖(f x) i‖ ^ 2 ≤ ∑' i, (M i i).re * τ * ‖x‖ ^ 2 :=
            Summable.tsum_le_tsum (fun i => by rw [hfx]; exact hcoord x i)
              (hasSum_normSq _).summable ((hd.mul_right τ).mul_right _)
        _ = (τ * ‖x‖) ^ 2 := by rw [tsum_mul_right, tsum_mul_right]; ring
    nlinarith [norm_nonneg (f x), mul_nonneg hτ (norm_nonneg x)]
  refine ⟨f.mkContinuous τ hbound, ?_⟩
  funext i j
  rw [operatorCoeff_apply, LinearMap.mkContinuous_apply, hfx, inner_single_right']
  show star (M j i) = M i j
  rw [psd_herm hM j i]

lemma pos_op {T : Type} {X : Matrix T T ℂ} (S : Hilbert T →L[ℂ] Hilbert T) (hS : operatorCoeff S = X)
    (hX : PSDForms X) (y : Hilbert T) : (inner ℂ y (S y)).im = 0 ∧ 0 ≤ (inner ℂ y (S y)).re := by
  let Q : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}
  have hQ : IsClosed Q :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hcont : Continuous (fun x : Hilbert T => inner ℂ x (S x)) :=
    continuous_id.inner S.continuous
  have h0 : Filter.Tendsto (fun s : Finset T => ∑ j ∈ s, y j • (lp.single 2 j (1:ℂ) : Hilbert T))
      Filter.atTop (nhds y) := hasSum_basis y
  have htend := (hcont.tendsto y).comp h0
  refine hQ.mem_of_tendsto htend (Filter.Eventually.of_forall (fun s => ?_))
  have := hX s (fun t => y t)
  show (inner ℂ (∑ j ∈ s, y j • (lp.single 2 j (1:ℂ) : Hilbert T))
      (S (∑ j ∈ s, y j • (lp.single 2 j (1:ℂ) : Hilbert T)))) ∈ Q
  have hf := form_eq S s id (fun t => y t)
  rw [hS] at hf
  simp only [id] at hf
  rw [← hf]
  exact this

open QAlgorithms.Papers.Independent.Next46.P31 (positiveSquareRoot) in
/-- U5: a matrix with positive finite forms and summable diagonal is trace class. -/
theorem psd_tc {T : Type} [Countable T] {M : Matrix T T ℂ} (hM : PSDForms M)
    (hd : Summable (fun i => (M i i).re)) :
    IsTraceClass M ∧ traceSize M ≤ ENNReal.ofReal (∑' i, (M i i).re) := by
  obtain ⟨A, hA⟩ := psd_op hM hd
  have hpos : 0 ≤ A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    obtain ⟨him, hre⟩ := pos_op A hA hM x
    have hz : inner ℂ (A x) x = inner ℂ x (A x) := by
      rw [← inner_conj_symm]; exact Complex.conj_eq_iff_im.mpr him
    rw [hz]
    refine ⟨?_, by simpa using hre⟩
    apply Complex.ext <;> simp [him]
  obtain ⟨hR, hRR⟩ := psr_facts A hpos
  set R := positiveSquareRoot A
  let w : T → Hilbert T := fun k => R (bvec k)
  have hw : ∀ k, ‖w k‖ * ‖w k‖ = (M k k).re := by
    intro k
    rw [← sq, sa_norm_sq hR hRR, inner_bvec_left, ← hA, operatorCoeff_apply]
    rfl
  have hcoef : ∀ a b, HasSum (fun k => w k a * star (w k b)) (M a b) := by
    intro a b
    have hw' : ∀ c k, w k c = star ((R (bvec c)) k) := by
      intro c k
      show (R (bvec k)) c = _
      rw [coord_eq_inner, sa_swap hR]
      exact inner_single_right' _ _
    have hwa : ∀ k, w k a = star ((R (bvec a)) k) := hw' a
    have hwb : ∀ k, star (w k b) = (R (bvec b)) k := by
      intro k
      rw [hw' b k, star_star]
    have h := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : T => ℂ) (R (bvec a)) (R (bvec b))
    have hval : inner ℂ (R (bvec a)) (R (bvec b)) = M a b := by
      rw [← sa_swap hR, show R (R (bvec b)) = (R * R) (bvec b) from rfl, hRR, inner_bvec_left,
        ← hA, operatorCoeff_apply]
      rfl
    rw [hval] at h
    have heq : (fun k => w k a * star (w k b)) =
        fun k => inner ℂ ((R (bvec a)) k) ((R (bvec b)) k) := by
      funext k
      rw [hwa, hwb]
      simp [RCLike.inner_apply, mul_comm]
    rw [heq]
    exact h
  have hs : Summable (fun k => ‖w k‖ * ‖w k‖) := by simp_rw [hw]; exact hd
  have := traceSize_le_of_countable w w hs hcoef
  simp_rw [hw] at this
  exact this

end RadiusPositiveArrays

end

end MainPart
section C3aPart

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators ENNReal ComplexOrder Topology Matrix

namespace RadiusFiniteContinuity

open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy)

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Coefficients of `A` in the eigenbasis of `B`. -/
def W (A B : Matrix F F ℂ) (hB : B.IsHermitian) : Matrix F F ℂ :=
  star (hB.eigenvectorUnitary : Matrix F F ℂ) * A * (hB.eigenvectorUnitary : Matrix F F ℂ)

lemma tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace = ∑ k, W A B hB k k * (f (hB.eigenvalues k) : ℂ) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [show A * ((hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) * star (hB.eigenvectorUnitary : Matrix F F ℂ))
      = (A * (hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues)) * star (hB.eigenvectorUnitary : Matrix F F ℂ)
      by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, W, Function.comp_apply]
  rfl

lemma re_tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace.re = ∑ k, (W A B hB k k).re * f (hB.eigenvalues k) := by
  rw [tr_mul_cfc A B hB f, Complex.re_sum]
  simp [Complex.mul_re]

lemma W_diag_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ W A B hB k k := by
  have h := hA.conjTranspose_mul_mul_same (hB.eigenvectorUnitary : Matrix F F ℂ)
  have := h.diag_nonneg (i := k)
  simpa [W, Matrix.star_eq_conjTranspose] using this

lemma W_re_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ (W A B hB k k).re :=
  (Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)).1

lemma W_eq_re (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = ((W A B hB k k).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)
  apply Complex.ext <;> simp [h.2]

lemma W_as_dot (A B : Matrix F F ℂ) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = star (fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) ⬝ᵥ
      (A *ᵥ fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) := by
  simp only [W, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Ustar_B_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    star (hB.eigenvectorUnitary : Matrix F F ℂ) * B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  have := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa using this

lemma U_mul_star (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2

lemma B_mul_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      (hB.eigenvectorUnitary : Matrix F F ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  rw [← Ustar_B_U B hB]
  calc B * (hB.eigenvectorUnitary : Matrix F F ℂ)
      = ((hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ)) * B *
          (hB.eigenvectorUnitary : Matrix F F ℂ) := by rw [U_mul_star, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma ker_iff (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ k, hB.eigenvalues k = 0 → W A B hB k k = 0 := by
  set U : Matrix F F ℂ := (hB.eigenvectorUnitary : Matrix F F ℂ) with hU
  constructor
  · intro h k hk
    have hv : B *ᵥ (fun j => U j k) = 0 := by
      funext j
      have := congrFun (congrFun (B_mul_U B hB) j) k
      rw [Matrix.mul_diagonal] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, hk] using this
    have hAv : A *ᵥ (fun j => U j k) = 0 := by
      have := h (show (fun j => U j k) ∈ LinearMap.ker B.mulVecLin by simpa using hv)
      simpa using this
    rw [W_as_dot, ← hU, hAv, dotProduct_zero]
  · intro h x hx
    have hx' : B *ᵥ x = 0 := by simpa using hx
    set w := star U *ᵥ x with hw
    have hxw : x = U *ᵥ w := by
      rw [hw, Matrix.mulVec_mulVec, hU, U_mul_star, Matrix.one_mulVec]
    have hbw : ∀ k, hB.eigenvalues k ≠ 0 → w k = 0 := by
      intro k hk
      have h0 : (star U * B * U) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← hxw, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
      rw [hU, Ustar_B_U] at h0
      have := congrFun h0 k
      rw [Matrix.mulVec_diagonal] at this
      simp only [Function.comp_apply, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h1 | h1
      · exact absurd (by simpa using h1) hk
      · exact h1
    have hAk : ∀ k, hB.eigenvalues k = 0 → A *ᵥ (fun j => U j k) = 0 := by
      intro k hk
      rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff hA]
      rw [← W_as_dot]
      exact h k hk
    show A *ᵥ x = 0
    rw [hxw, Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : hB.eigenvalues k = 0
    · have := congrFun (hAk k hk) i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [Matrix.mul_apply, this, zero_mul]
    · rw [hbw k hk, mul_zero]

/-- The `ε`-regularised Lindblad expression. -/
def gε (A B : Matrix F F ℂ) (ε : ℝ) : ℝ :=
  (A * cfc Real.log A).trace.re - (A * cfc (fun x => Real.log (x + ε)) B).trace.re +
    B.trace.re - A.trace.re

lemma fre_val (A B : Matrix F F ℂ) :
    (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
      (A * cfc Real.log A).trace.re - (A * cfc Real.log B).trace.re + B.trace.re - A.trace.re := by
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]

/-- Lindblad's finite relative entropy is the increasing limit of its `ε`-regularisations. -/
theorem fre_iSup (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A B = ⨆ n : ℕ, ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) := by
  have hH := hB.isHermitian
  have hg : ∀ ε, gε A B ε = ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
      ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + ε) := by
    intro ε; rw [gε, re_tr_mul_cfc A B hH]; ring
  have hc0 : ∀ k, 0 ≤ (W A B hH k k).re := fun k => W_re_nonneg A B hA hH k
  have hb0 : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hB.eigenvalues_nonneg k
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1)))) := by
    refine monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal ?_
    rw [hg, hg]
    have : ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / (((n+1:ℕ):ℝ) + 1)) ≤
        ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / ((n:ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
      have h1 : 1 / (((n+1:ℕ):ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
      exact Real.log_le_log (by have := hεpos (n+1); linarith [hb0 k]) (by linarith)
    linarith
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold finiteRelativeEntropy
  split_ifs with hker
  · have hz := (ker_iff A B hA hH).mp hker
    have hcz : ∀ k, hH.eigenvalues k = 0 → (W A B hH k k).re = 0 := fun k hk => by simp [hz k hk]
    have hval : (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
        ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k) := by
      rw [fre_val, re_tr_mul_cfc A B hH]; ring
    have hlim : Tendsto (fun n : ℕ => gε A B (1 / ((n:ℝ) + 1))) atTop
        (𝓝 (((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k))) := by
      simp_rw [hg]
      refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ => ?_)
      by_cases hk : hH.eigenvalues k = 0
      · simp [hcz k hk]
      · refine Tendsto.const_mul _ ?_
        have hpos : 0 < hH.eigenvalues k := lt_of_le_of_ne (hb0 k) (Ne.symm hk)
        have h2 : Tendsto (fun n : ℕ => hH.eigenvalues k + 1 / ((n:ℝ) + 1)) atTop
            (𝓝 (hH.eigenvalues k)) := by
          simpa using (tendsto_const_nhds (x := hH.eigenvalues k)).add hε0
        exact ((Real.continuousAt_log hpos.ne').tendsto).comp h2
    rw [hval]
    exact (tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal hlim)).symm
  · have hz : ¬ ∀ k, hH.eigenvalues k = 0 → W A B hH k k = 0 :=
      fun h => hker ((ker_iff A B hA hH).mpr h)
    push Not at hz
    obtain ⟨k0, hk0, hW⟩ := hz
    have hc0pos : 0 < (W A B hH k0 k0).re := by
      rcases (hc0 k0).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [W_eq_re A B hA hH k0, ← h]; simp) hW
    symm
    rw [iSup_eq_top]
    intro r hr
    have hlow : ∀ n : ℕ, ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1) ≤ gε A B (1 / ((n:ℝ) + 1)) := by
      intro n
      rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, zero_add, one_div, Real.log_inv]
      have : ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + ((n:ℝ) + 1)⁻¹)
          ≤ ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
        have h1 : ((n:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
        have h2 : 0 < ((n:ℝ) + 1)⁻¹ := by positivity
        exact Real.log_le_log (by linarith [hb0 k]) (by linarith)
      linarith
    have htend : Tendsto (fun n : ℕ => ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1)) atTop atTop := by
      refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hc0pos ?_)
      exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop r.toReal).exists
    refine ⟨n, ?_⟩
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr.ne).symm
      _ < ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith [hlow n])

/-! ## Continuity of the regularised expression and lower semicontinuity -/

lemma spec_nonneg (M : Matrix F F ℂ) (hM : M.PosSemidef) : spectrum ℝ M ⊆ Set.Ici 0 := by
  intro x hx
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hM.eigenvalues_nonneg k

open scoped Matrix.Norms.L2Operator in
lemma cfc_contOn_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) :
    ContinuousOn (fun M : Matrix F F ℂ => cfc f M) {M | M.PosSemidef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (𝕜 := ℝ) (s := s) f (a := fun M => M) ?_ continuousOn_id
    (fun M hM => hM.isHermitian.isSelfAdjoint) hf
  refine hs.mem_nhdsSet.mpr (Set.iUnion₂_subset fun M hM => (spec_nonneg M hM).trans hsub)

lemma tendsto_cfc_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) {a : ℕ → Matrix F F ℂ} {A : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hA : A.PosSemidef) (h : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => cfc f (a n)) atTop (𝓝 (cfc f A)) := by
  have hc := (cfc_contOn_psd (F := F) f s hs hsub hf) A hA
  exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall ha⟩)

lemma mul_cfc_log (A : Matrix F F ℂ) (hA : A.IsHermitian) :
    A * cfc Real.log A = cfc (fun x => x * Real.log x) A := by
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  rw [cfc_mul (fun x => x) Real.log A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint]

lemma tr_re_tendsto {M : ℕ → Matrix F F ℂ} {M0 : Matrix F F ℂ} (h : Tendsto M atTop (𝓝 M0)) :
    Tendsto (fun n => (M n).trace.re) atTop (𝓝 M0.trace.re) :=
  ((Complex.continuous_re.comp (continuous_id.matrix_trace)).tendsto M0).comp h

lemma gε_tendsto (ε : ℝ) (hε : 0 < ε) {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => gε (a n) (b n) ε) atTop (𝓝 (gε A B ε)) := by
  have h1 : Tendsto (fun n => cfc (fun x => x * Real.log x) (a n)) atTop
      (𝓝 (cfc (fun x => x * Real.log x) A)) :=
    tendsto_cfc_psd _ Set.univ isOpen_univ (Set.subset_univ _)
      (Real.continuous_mul_log.continuousOn) ha hA hta
  have h2 : Tendsto (fun n => cfc (fun x => Real.log (x + ε)) (b n)) atTop
      (𝓝 (cfc (fun x => Real.log (x + ε)) B)) := by
    refine tendsto_cfc_psd _ (Set.Ioi (-ε)) isOpen_Ioi
      (fun x hx => by simp only [Set.mem_Ici] at hx; simp only [Set.mem_Ioi]; linarith) ?_ hb hB htb
    refine ContinuousOn.log (by fun_prop) fun x hx => ?_
    simp only [Set.mem_Ioi] at hx; linarith
  have h3 := tr_re_tendsto (hta.mul h2)
  have h4 := tr_re_tendsto h1
  have h5 := tr_re_tendsto hta
  have h6 := tr_re_tendsto htb
  have e : ∀ n, gε (a n) (b n) ε = (cfc (fun x => x * Real.log x) (a n)).trace.re -
      (a n * cfc (fun x => Real.log (x + ε)) (b n)).trace.re + (b n).trace.re - (a n).trace.re :=
    fun n => by rw [gε, mul_cfc_log _ (ha n).isHermitian]
  rw [show gε A B ε = (cfc (fun x => x * Real.log x) A).trace.re -
      (A * cfc (fun x => Real.log (x + ε)) B).trace.re + B.trace.re - A.trace.re by
    rw [gε, mul_cfc_log _ hA.isHermitian]]
  simp_rw [e]
  exact ((h4.sub h3).add h6).sub h5

/-- Lower semicontinuity of Lindblad's finite relative entropy on positive matrices. -/
theorem fre_lsc {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    finiteRelativeEntropy A B ≤ liminf (fun n => finiteRelativeEntropy (a n) (b n)) atTop := by
  rw [fre_iSup A B hA hB]
  refine iSup_le fun m => ?_
  have hε : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
  have ht := ENNReal.tendsto_ofReal (gε_tendsto _ hε ha hb hA hB hta htb)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [fre_iSup _ _ (ha n) (hb n)]
  exact le_iSup (fun m : ℕ => ENNReal.ofReal (gε (a n) (b n) (1 / ((m:ℝ) + 1)))) m

end RadiusFiniteContinuity

namespace RadiusFiniteDPI

open RadiusFiniteContinuity

open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy)

/-! ## Functional calculus of block / isometric embeddings (f 0 = 0) -/

lemma exists_poly (s : Finset ℝ) (f : ℝ → ℝ) : ∃ p : Polynomial ℝ, ∀ x ∈ s, p.eval x = f x := by
  refine ⟨Lagrange.interpolate s id f, fun x hx => ?_⟩
  have := Lagrange.eval_interpolate_at_node (s := s) (v := id) f (Set.injOn_id _) hx
  simpa using this

lemma aeval_succ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (p : Polynomial ℝ)
    (h0 : p.coeff 0 = 0) :
    Polynomial.aeval M p = ∑ i ∈ Finset.range p.natDegree, p.coeff (i+1) • M ^ (i+1) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree), Finset.sum_range_succ', h0,
    zero_smul, add_zero]

lemma cfc_eq_aeval {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (p : Polynomial ℝ) (f : ℝ → ℝ) (hs : ∀ x ∈ spectrum ℝ A, p.eval x = f x) :
    cfc f A = Polynomial.aeval A p := by
  rw [← cfc_polynomial p A hA.isSelfAdjoint]
  exact cfc_congr (fun x hx => (hs x hx).symm)

variable {S1 S2 T : Type} [Fintype S1] [DecidableEq S1] [Fintype S2] [DecidableEq S2]
  [Fintype T] [DecidableEq T]

lemma cfc_blocks (M : Matrix T T ℂ) (A1 : Matrix S1 S1 ℂ) (A2 : Matrix S2 S2 ℂ)
    (V1 : Matrix T S1 ℂ) (V2 : Matrix T S2 ℂ)
    (hM : M.IsHermitian) (h1 : A1.IsHermitian) (h2 : A2.IsHermitian)
    (hpow : ∀ n : ℕ, M ^ (n+1) = V1 * A1 ^ (n+1) * V1ᴴ + V2 * A2 ^ (n+1) * V2ᴴ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f M = V1 * cfc f A1 * V1ᴴ + V2 * cfc f A2 * V2ᴴ := by
  have fM : (spectrum ℝ M).Finite := Matrix.finite_real_spectrum
  have f1 : (spectrum ℝ A1).Finite := Matrix.finite_real_spectrum
  have f2 : (spectrum ℝ A2).Finite := Matrix.finite_real_spectrum
  obtain ⟨p, hp⟩ := exists_poly (insert 0 (fM.toFinset ∪ f1.toFinset ∪ f2.toFinset)) f
  have h0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp 0 (Finset.mem_insert_self _ _), hf]
  rw [cfc_eq_aeval M hM p f (fun x hx => hp x (by simp [hx])),
    cfc_eq_aeval A1 h1 p f (fun x hx => hp x (by simp [hx])),
    cfc_eq_aeval A2 h2 p f (fun x hx => hp x (by simp [hx])),
    aeval_succ _ p h0, aeval_succ _ p h0, aeval_succ _ p h0]
  simp only [hpow, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

lemma pow_blocks (A1 : Matrix S1 S1 ℂ) (A2 : Matrix S2 S2 ℂ)
    (V1 : Matrix T S1 ℂ) (V2 : Matrix T S2 ℂ)
    (e1 : V1ᴴ * V1 * A1 = A1) (e2 : V2ᴴ * V2 * A2 = A2) (e12 : V1ᴴ * V2 = 0) (n : ℕ) :
    (V1 * A1 * V1ᴴ + V2 * A2 * V2ᴴ) ^ (n+1) =
      V1 * A1 ^ (n+1) * V1ᴴ + V2 * A2 ^ (n+1) * V2ᴴ := by
  have e21 : V2ᴴ * V1 = 0 := by
    have := congrArg Matrix.conjTranspose e12
    simpa [Matrix.conjTranspose_mul] using this
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ A1 (n+1), pow_succ A2 (n+1)]
    have k1 : V1 * A1 ^ (n+1) * V1ᴴ * (V1 * A1 * V1ᴴ) = V1 * (A1 ^ (n+1) * A1) * V1ᴴ := by
      calc V1 * A1 ^ (n+1) * V1ᴴ * (V1 * A1 * V1ᴴ) = V1 * A1 ^ (n+1) * (V1ᴴ * V1 * A1) * V1ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [e1]; simp only [Matrix.mul_assoc]
    have k2 : V2 * A2 ^ (n+1) * V2ᴴ * (V2 * A2 * V2ᴴ) = V2 * (A2 ^ (n+1) * A2) * V2ᴴ := by
      calc V2 * A2 ^ (n+1) * V2ᴴ * (V2 * A2 * V2ᴴ) = V2 * A2 ^ (n+1) * (V2ᴴ * V2 * A2) * V2ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]
    have k3 : V1 * A1 ^ (n+1) * V1ᴴ * (V2 * A2 * V2ᴴ) = 0 := by
      calc V1 * A1 ^ (n+1) * V1ᴴ * (V2 * A2 * V2ᴴ) = V1 * A1 ^ (n+1) * (V1ᴴ * V2) * A2 * V2ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [e12]; simp
    have k4 : V2 * A2 ^ (n+1) * V2ᴴ * (V1 * A1 * V1ᴴ) = 0 := by
      calc V2 * A2 ^ (n+1) * V2ᴴ * (V1 * A1 * V1ᴴ) = V2 * A2 ^ (n+1) * (V2ᴴ * V1) * A1 * V1ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [e21]; simp
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, k1, k2, k3, k4]
    abel

/-- Functional calculus commutes with an isometric embedding when `f 0 = 0`. -/
lemma cfc_iso (A : Matrix S1 S1 ℂ) (hA : A.IsHermitian) (V : Matrix T S1 ℂ) (hV : Vᴴ * V = 1)
    (f : ℝ → ℝ) (hf : f 0 = 0) : cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ := by
  have hM : (V * A * Vᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose V hA
  have h := cfc_blocks (V * A * Vᴴ) A (0 : Matrix S1 S1 ℂ) V (0 : Matrix T S1 ℂ) hM hA
    Matrix.isHermitian_zero (fun n => by
      have := pow_blocks A (0 : Matrix S1 S1 ℂ) V (0 : Matrix T S1 ℂ) (by rw [hV, Matrix.one_mul])
        (by simp) (by simp) n
      simpa using this) f hf
  simpa using h

/-! ## Isometric invariance of Lindblad's finite relative entropy -/

lemma ker_iso (A B : Matrix S1 S1 ℂ) (V : Matrix T S1 ℂ) (hV : Vᴴ * V = 1) :
    LinearMap.ker (V * B * Vᴴ).mulVecLin ≤ LinearMap.ker (V * A * Vᴴ).mulVecLin ↔
      LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  constructor
  · intro h x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have h1 : (V * B * Vᴴ) *ᵥ (V *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have h2 := h (show V *ᵥ x ∈ LinearMap.ker (V * B * Vᴴ).mulVecLin by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h1)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mulVec_mulVec] at h2
    have := congrArg (fun z => Vᴴ *ᵥ z) h2
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rwa [← Matrix.mul_assoc, hV, Matrix.one_mul] at this
  · intro h y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy ⊢
    have h1 : B *ᵥ (Vᴴ *ᵥ y) = 0 := by
      have := congrArg (fun z => Vᴴ *ᵥ z) hy
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rw [Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul] at this
      exact this
    have h2 := h (show Vᴴ *ᵥ y ∈ LinearMap.ker B.mulVecLin by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h1)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

lemma tr_iso (X : Matrix S1 S1 ℂ) (V : Matrix T S1 ℂ) (hV : Vᴴ * V = 1) :
    (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]

lemma mul_iso (X Y : Matrix S1 S1 ℂ) (V : Matrix T S1 ℂ) (hV : Vᴴ * V = 1) :
    (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := by
  calc (V * X * Vᴴ) * (V * Y * Vᴴ) = V * X * (Vᴴ * V) * Y * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (X * Y) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem fre_iso (A B : Matrix S1 S1 ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (V : Matrix T S1 ℂ) (hV : Vᴴ * V = 1) :
    finiteRelativeEntropy (V * A * Vᴴ) (V * B * Vᴴ) = finiteRelativeEntropy A B := by
  unfold finiteRelativeEntropy
  rw [ker_iso A B V hV, cfc_iso A hA V hV _ Real.log_zero, cfc_iso B hB V hV _ Real.log_zero,
    mul_iso _ _ V hV, mul_iso _ _ V hV]
  have e : ∀ X Y Z W : Matrix S1 S1 ℂ, V * X * Vᴴ - V * Y * Vᴴ + V * Z * Vᴴ - V * W * Vᴴ =
      V * (X - Y + Z - W) * Vᴴ := by
    intro X Y Z W; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  rw [e, tr_iso _ V hV]

/-! ## Shift continuity: D_L(X + δ, Y + δ) → D_L(X, Y) as δ → 0 -/

section Shift
variable {F : Type} [Fintype F] [DecidableEq F]

lemma cfc_shift (Y : Matrix F F ℂ) (hY : Y.IsHermitian) (g : ℝ → ℝ) (δ : ℝ) :
    cfc g (Y + δ • (1 : Matrix F F ℂ)) = cfc (fun x => g (x + δ)) Y := by
  have hfin : (spectrum ℝ Y).Finite := Matrix.finite_real_spectrum
  have h1 : cfc (fun x : ℝ => x + δ) Y = Y + δ • (1 : Matrix F F ℂ) := by
    rw [cfc_add_const δ (fun x => x) Y (hfin.continuousOn _) hY.isSelfAdjoint,
      cfc_id' ℝ Y hY.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [← h1, ← cfc_comp' g (fun x => x + δ) Y ((hfin.image _).continuousOn _) (hfin.continuousOn _)
    hY.isSelfAdjoint]

lemma W_shift (X Y : Matrix F F ℂ) (hY : Y.IsHermitian) (δ : ℝ) (k : F) :
    W (X + δ • (1 : Matrix F F ℂ)) Y hY k k = W X Y hY k k + δ := by
  have hu : star (hY.eigenvectorUnitary : Matrix F F ℂ) * (hY.eigenvectorUnitary : Matrix F F ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2
  simp only [W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  simp

lemma posDef_shift (X : Matrix F F ℂ) (hX : X.PosSemidef) (δ : ℝ) (hδ : 0 < δ) :
    (X + δ • (1 : Matrix F F ℂ)).PosDef := by
  have h1 : (δ • (1 : Matrix F F ℂ)).PosDef := Matrix.PosDef.one.smul hδ
  exact Matrix.PosDef.posSemidef_add hX h1

lemma ker_posDef (A B : Matrix F F ℂ) (hB : B.PosDef) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  by_cases h0 : x = 0
  · simp [h0]
  · have := hB.dotProduct_mulVec_pos h0
    rw [hx, dotProduct_zero] at this
    exact absurd this (lt_irrefl 0)

theorem fre_shift_tendsto (X Y : Matrix F F ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hk : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    Tendsto (fun n : ℕ => finiteRelativeEntropy (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ))
      (Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ))) atTop (𝓝 (finiteRelativeEntropy X Y)) := by
  have hδ0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have heq : ∀ n : ℕ, finiteRelativeEntropy (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ))
      (Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) =
      ENNReal.ofReal (((X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) *
        cfc Real.log (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) -
        (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) *
        cfc Real.log (Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) +
        (Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) -
        (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ))).trace.re) := by
    intro n
    unfold finiteRelativeEntropy
    rw [if_pos (ker_posDef _ _ (posDef_shift Y hY _ (hδpos n)))]
  rw [funext heq]
  unfold finiteRelativeEntropy
  rw [if_pos hk]
  refine ENNReal.tendsto_ofReal ?_
  simp only [fre_val]
  have hXn : Tendsto (fun n : ℕ => X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) atTop (𝓝 X) := by
    have := (tendsto_const_nhds (x := X)).add (hδ0.smul_const (1 : Matrix F F ℂ))
    simpa using this
  have hYn : Tendsto (fun n : ℕ => Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) atTop (𝓝 Y) := by
    have := (tendsto_const_nhds (x := Y)).add (hδ0.smul_const (1 : Matrix F F ℂ))
    simpa using this
  have t1 : Tendsto (fun n : ℕ => ((X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) *
      cfc Real.log (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ))).trace.re) atTop
      (𝓝 (X * cfc Real.log X).trace.re) := by
    have e : ∀ n : ℕ, (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) *
        cfc Real.log (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) =
        cfc (fun x => x * Real.log x) (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) :=
      fun n => mul_cfc_log _ (posDef_shift X hX _ (hδpos n)).isHermitian
    simp_rw [e]
    rw [mul_cfc_log X hX.isHermitian]
    exact tr_re_tendsto (tendsto_cfc_psd _ Set.univ isOpen_univ (Set.subset_univ _)
      Real.continuous_mul_log.continuousOn
      (fun n => (posDef_shift X hX _ (hδpos n)).posSemidef) hX hXn)
  have t2 : Tendsto (fun n : ℕ => ((X + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ)) *
      cfc Real.log (Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix F F ℂ))).trace.re) atTop
      (𝓝 (X * cfc Real.log Y).trace.re) := by
    simp_rw [cfc_shift Y hY.isHermitian Real.log, re_tr_mul_cfc _ Y hY.isHermitian, W_shift]
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk0 : hY.isHermitian.eigenvalues k = 0
    · have hW : W X Y hY.isHermitian k k = 0 := (ker_iff X Y hX hY.isHermitian).mp hk k hk0
      rw [hW, hk0]
      simp only [Complex.add_re, Complex.zero_re, Complex.ofReal_re, zero_add, Real.log_zero,
        mul_zero]
      have h2 := (Real.continuous_mul_log.tendsto 0).comp hδ0
      rw [zero_mul] at h2
      exact Tendsto.congr (fun n => by simp) h2
    · refine Tendsto.mul ?_ ?_
      · simp only [Complex.add_re, Complex.ofReal_re]
        simpa using (tendsto_const_nhds (x := (W X Y hY.isHermitian k k).re)).add hδ0
      · refine ((Real.continuousAt_log hk0).tendsto).comp ?_
        simpa using (tendsto_const_nhds (x := hY.isHermitian.eigenvalues k)).add hδ0
  exact ((t1.sub t2).add (tr_re_tendsto hYn)).sub (tr_re_tendsto hXn)

end Shift

/-! ## Partial-trace monotonicity for positive definite pairs, from eq_4 (Proved ca864458) -/

section PTM
open WildeQIT (partialTraceRight)
open SimpleSSA.Monotone (relEntropy)

/-- `SimpleSSA.Monotone.eq_4` (Nielsen-Petz (4), Proved on the platform as ca864458), as a hypothesis. -/
def EQ4 : Prop := ∀ {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    (ρ σ : Matrix (A × B) (A × B) ℂ), QAlgorithms.IsDensityMatrix ρ → ρ.PosDef →
    QAlgorithms.IsDensityMatrix σ → σ.PosDef →
    relEntropy (partialTraceRight ρ) (partialTraceRight σ) ≤ relEntropy ρ σ

variable {F : Type} [Fintype F] [DecidableEq F]

lemma spec_pos (M : Matrix F F ℂ) (hM : M.PosDef) : ∀ x ∈ spectrum ℝ M, 0 < x := by
  intro x hx
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hM.eigenvalues_pos k

lemma cfc_log_smul (ρ : Matrix F F ℂ) (hρ : ρ.PosDef) (a : ℝ) (ha : 0 < a) :
    cfc Real.log (a • ρ) = Real.log a • (1 : Matrix F F ℂ) + cfc Real.log ρ := by
  have hfin : (spectrum ℝ ρ).Finite := Matrix.finite_real_spectrum
  rw [← cfc_comp_smul a Real.log ρ ((hfin.image _).continuousOn _) hρ.isHermitian.isSelfAdjoint]
  have : cfc (fun x => Real.log (a • x)) ρ = cfc (fun x => Real.log a + Real.log x) ρ := by
    refine cfc_congr fun x hx => ?_
    have hx0 := spec_pos ρ hρ x hx
    simp only [smul_eq_mul]
    rw [Real.log_mul ha.ne' hx0.ne']
  rw [this, cfc_const_add (Real.log a) Real.log ρ (hfin.continuousOn _) hρ.isHermitian.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

lemma re_tr_scale (ρ σ : Matrix F F ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    ((a • ρ) * cfc Real.log (a • ρ) - (a • ρ) * cfc Real.log (b • σ) + b • σ - a • ρ).trace.re =
      a * relEntropy ρ σ + (a * Real.log a - a * Real.log b - a) * ρ.trace.re +
        b * σ.trace.re := by
  rw [cfc_log_smul ρ hρ a ha, cfc_log_smul σ hσ b hb]
  simp only [relEntropy, TroppMatrixConcentration.matrixLog, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  ring

lemma trace_ofReal (X : Matrix F F ℂ) (hX : X.IsHermitian) : X.trace = ((X.trace.re : ℝ) : ℂ) := by
  rw [hX.trace_eq_sum_eigenvalues]
  simp

lemma trace_pos [Nonempty F] (X : Matrix F F ℂ) (hX : X.PosDef) : 0 < X.trace.re := by
  rw [hX.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => by simpa using hX.eigenvalues_pos i) Finset.univ_nonempty

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

lemma ptr_smul (a : ℝ) (X : Matrix (T × E) (T × E) ℂ) :
    partialTraceRight (a • X) = a • partialTraceRight X := by
  ext i j; simp [partialTraceRight, Finset.smul_sum]

lemma ptr_add (X Y : Matrix (T × E) (T × E) ℂ) :
    partialTraceRight (X + Y) = partialTraceRight X + partialTraceRight Y := by
  ext i j; simp [partialTraceRight, Finset.sum_add_distrib]

lemma ptr_trace (X : Matrix (T × E) (T × E) ℂ) : (partialTraceRight X).trace = X.trace := by
  simp [partialTraceRight, Matrix.trace, Fintype.sum_prod_type]

lemma ptr_herm (X : Matrix (T × E) (T × E) ℂ) (hX : X.IsHermitian) :
    (partialTraceRight X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialTraceRight, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.conjTranspose_apply, hX.eq]

def lift (x : T → ℂ) (k : E) : T × E → ℂ := fun p => if p.2 = k then x p.1 else 0

lemma ptr_quad (X : Matrix (T × E) (T × E) ℂ) (x : T → ℂ) :
    star x ⬝ᵥ (partialTraceRight X *ᵥ x) = ∑ k : E, star (lift x k) ⬝ᵥ (X *ᵥ lift x k) := by
  simp only [dotProduct, Matrix.mulVec, partialTraceRight, Matrix.of_apply, Fintype.sum_prod_type,
    Pi.star_apply, lift]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_eq, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

lemma ptr_posDef [Nonempty E] (X : Matrix (T × E) (T × E) ℂ) (hX : X.PosDef) :
    (partialTraceRight X).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ptr_herm X hX.isHermitian) fun x hx => ?_
  rw [ptr_quad]
  obtain ⟨k0⟩ := ‹Nonempty E›
  have hnn : ∀ k, 0 ≤ star (lift x k) ⬝ᵥ (X *ᵥ lift x k) := fun k =>
    hX.posSemidef.dotProduct_mulVec_nonneg _
  have hpos : 0 < star (lift x k0) ⬝ᵥ (X *ᵥ lift x k0) := by
    refine hX.dotProduct_mulVec_pos ?_
    intro h; apply hx; funext i
    have := congrFun h (i, k0)
    simpa [lift] using this
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k0))

lemma density_of (X : Matrix F F ℂ) (hX : X.PosDef) (ha : 0 < X.trace.re) :
    QAlgorithms.IsDensityMatrix ((X.trace.re)⁻¹ • X) := by
  refine ⟨(hX.smul (inv_pos.mpr ha)).posSemidef, ?_⟩
  rw [Matrix.trace_smul, trace_ofReal X hX.isHermitian, Complex.real_smul]
  simp only [Complex.ofReal_re]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one]

theorem ptm_pd (h4 : EQ4) [Nonempty T] [Nonempty E] (X Y : Matrix (T × E) (T × E) ℂ)
    (hX : X.PosDef) (hY : Y.PosDef) :
    finiteRelativeEntropy (partialTraceRight X) (partialTraceRight Y) ≤
      finiteRelativeEntropy X Y := by
  have ha := trace_pos X hX
  have hb := trace_pos Y hY
  have hρ : ((X.trace.re)⁻¹ • X).PosDef := hX.smul (inv_pos.mpr ha)
  have hσ : ((Y.trace.re)⁻¹ • Y).PosDef := hY.smul (inv_pos.mpr hb)
  have dρ := density_of X hX ha
  have dσ := density_of Y hY hb
  have key := h4 _ _ dρ hρ dσ hσ
  have pρ := ptr_posDef _ hρ
  have pσ := ptr_posDef _ hσ
  have eX : X = X.trace.re • ((X.trace.re)⁻¹ • X) := (smul_inv_smul₀ ha.ne' X).symm
  have eY : Y = Y.trace.re • ((Y.trace.re)⁻¹ • Y) := (smul_inv_smul₀ hb.ne' Y).symm
  have t1 : ((X.trace.re)⁻¹ • X).trace.re = 1 := by rw [dρ.2]; simp
  have t2 : ((Y.trace.re)⁻¹ • Y).trace.re = 1 := by rw [dσ.2]; simp
  have t3 : (partialTraceRight ((X.trace.re)⁻¹ • X)).trace.re = 1 := by rw [ptr_trace, t1]
  have t4 : (partialTraceRight ((Y.trace.re)⁻¹ • Y)).trace.re = 1 := by rw [ptr_trace, t2]
  generalize X.trace.re = a at *
  generalize Y.trace.re = b at *
  rw [eX, eY, ptr_smul a, ptr_smul b]
  unfold finiteRelativeEntropy
  rw [if_pos (ker_posDef _ _ (pσ.smul hb)), if_pos (ker_posDef _ _ (hσ.smul hb)),
    re_tr_scale _ _ pρ pσ a b ha hb, re_tr_scale _ _ hρ hσ a b ha hb, t1, t2, t3, t4]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_left key ha.le]

end PTM

/-! ## Stinespring dilation of a finite CPTP map from its Choi matrix -/

section Stine
open WildeQIT (partialTraceRight)
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

lemma psd_decomp {P : Type} [Fintype P] [DecidableEq P] (C : Matrix P P ℂ) (hC : C.PosSemidef) :
    ∃ w : P → P → ℂ, ∀ p q, C p q = ∑ k, w k p * star (w k q) := by
  refine ⟨fun k p => ((Real.sqrt (hC.isHermitian.eigenvalues k) : ℝ) : ℂ) *
    (hC.isHermitian.eigenvectorUnitary : Matrix P P ℂ) p k, fun p q => ?_⟩
  have hs := hC.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_lhs => rw [hs]
  simp only [Matrix.mul_apply, Matrix.mul_diagonal, Function.comp_apply, Matrix.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl := hC.eigenvalues_nonneg k
  have hsq : ((Real.sqrt (hC.isHermitian.eigenvalues k) : ℝ) : ℂ) *
      ((Real.sqrt (hC.isHermitian.eigenvalues k) : ℝ) : ℂ) = (hC.isHermitian.eigenvalues k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl]
  simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Function.comp_apply]
  have hr : (RCLike.ofReal (hC.isHermitian.eigenvalues k) : ℂ) = (hC.isHermitian.eigenvalues k : ℂ) := rfl
  rw [hr]
  linear_combination (-((hC.isHermitian.eigenvectorUnitary : Matrix P P ℂ) p k *
    (starRingEnd ℂ) ((hC.isHermitian.eigenvectorUnitary : Matrix P P ℂ) q k))) * hsq

theorem stinespring (Λ : Matrix S S ℂ → Matrix T T ℂ)
    (hlin : ∀ X, Λ X = ∑ i, ∑ j, X i j • Λ (Matrix.single i j 1))
    (hC : (Matrix.of fun p q : S × T => Λ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef)
    (hTP : ∀ i j, (Λ (Matrix.single i j 1)).trace = if i = j then 1 else 0) :
    ∃ V : Matrix (T × (S × T)) S ℂ, Vᴴ * V = 1 ∧ ∀ X, Λ X = partialTraceRight (V * X * Vᴴ) := by
  obtain ⟨w, hw⟩ := psd_decomp _ hC
  have hC' : ∀ i j a b, Λ (Matrix.single i j 1) a b = ∑ k, w k (i, a) * star (w k (j, b)) :=
    fun i j a b => by simpa using hw (i, a) (j, b)
  refine ⟨Matrix.of fun r i => w r.2 (i, r.1), ?_, fun X => ?_⟩
  · ext i j
    have h := hTP j i
    simp only [Matrix.trace, Matrix.diag, hC', Fintype.sum_prod_type] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    rw [show (if i = j then (1:ℂ) else 0) = if j = i then 1 else 0 by
      by_cases hij : i = j <;> simp [hij, eq_comm], ← h]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => mul_comm _ _
  · ext a b
    rw [hlin X]
    simp only [partialTraceRight, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hC', Finset.mul_sum, Finset.sum_mul]
    refine Eq.symm ((Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans (Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_)))
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring

end Stine

/-! ## Finite data processing for CPTP maps (C3a core) -/

section FDPI
open WildeQIT (partialTraceRight)

lemma ptr_psd {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (X : Matrix (T × E) (T × E) ℂ) (hX : X.PosSemidef) : (partialTraceRight X).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ptr_herm X hX.isHermitian) fun x => by
    rw [ptr_quad]; exact Finset.sum_nonneg fun k _ => hX.dotProduct_mulVec_nonneg _

/-- Lindblad-Uhlmann monotonicity of the finite relative entropy under a finite CPTP map,
given by linearity on matrix units, a positive semidefinite Choi matrix and trace preservation. -/
theorem fdpi_tp (h4 : EQ4) {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T]
    (Λ : Matrix S S ℂ → Matrix T T ℂ)
    (hlin : ∀ X, Λ X = ∑ i, ∑ j, X i j • Λ (Matrix.single i j 1))
    (hC : (Matrix.of fun p q : S × T => Λ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef)
    (hTP : ∀ i j, (Λ (Matrix.single i j 1)).trace = if i = j then 1 else 0)
    (A B : Matrix S S ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy (Λ A) (Λ B) ≤ finiteRelativeEntropy A B := by
  by_cases hk : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  swap
  · rw [show finiteRelativeEntropy A B = ⊤ by unfold finiteRelativeEntropy; rw [if_neg hk]]
    exact le_top
  obtain ⟨V, hV, hΛ⟩ := stinespring Λ hlin hC hTP
  rw [hΛ A, hΛ B, ← fre_iso A B hA.isHermitian hB.isHermitian V hV]
  have hX : (V * A * Vᴴ).PosSemidef := hA.mul_mul_conjTranspose_same V
  have hY : (V * B * Vᴴ).PosSemidef := hB.mul_mul_conjTranspose_same V
  have hkXY := (ker_iso A B V hV).mpr hk
  generalize V * A * Vᴴ = X at *
  generalize V * B * Vᴴ = Y at *
  have hδ0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hXn : ∀ n : ℕ, (X + (1 / ((n:ℝ) + 1)) • (1 : Matrix (T × (S × T)) (T × (S × T)) ℂ)).PosDef :=
    fun n => posDef_shift X hX _ (hδpos n)
  have hYn : ∀ n : ℕ, (Y + (1 / ((n:ℝ) + 1)) • (1 : Matrix (T × (S × T)) (T × (S × T)) ℂ)).PosDef :=
    fun n => posDef_shift Y hY _ (hδpos n)
  have tl : ∀ Z : Matrix (T × (S × T)) (T × (S × T)) ℂ, Tendsto (fun n : ℕ =>
      partialTraceRight (Z + (1 / ((n:ℝ) + 1)) • (1 : Matrix (T × (S × T)) (T × (S × T)) ℂ)))
      atTop (𝓝 (partialTraceRight Z)) := by
    intro Z
    simp only [ptr_add, ptr_smul]
    simpa using (tendsto_const_nhds (x := partialTraceRight Z)).add
      (hδ0.smul_const (partialTraceRight (1 : Matrix (T × (S × T)) (T × (S × T)) ℂ)))
  have l1 := RadiusFiniteContinuity.fre_lsc (fun n => (ptr_posDef _ (hXn n)).posSemidef)
    (fun n => (ptr_posDef _ (hYn n)).posSemidef) (ptr_psd X hX) (ptr_psd Y hY) (tl X) (tl Y)
  have l2 := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n : ℕ =>
    ptm_pd h4 _ _ (hXn n) (hYn n))
  have l3 := (fre_shift_tendsto X Y hX hY hkXY).liminf_eq
  exact l1.trans (l2.trans l3.le)

end FDPI

/-! ## Block lemma: adding a scalar block only increases Lindblad's relative entropy -/
section Block
variable {S1 T : Type} [Fintype S1] [DecidableEq S1] [Fintype T] [DecidableEq T]

def sc (a : ℂ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => a

lemma sc_alg (a : ℝ) : sc (a : ℂ) = algebraMap ℝ (Matrix Unit Unit ℂ) a := by
  ext i j; simp [sc, Matrix.algebraMap_matrix_apply]

lemma klein_sc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ a * Real.log a - a * Real.log b + b - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp; linarith
  · have hb' : 0 < b := lt_of_le_of_ne hb (fun h0 => absurd (hab h0.symm) h.ne')
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hb')
    rw [Real.log_div h.ne' hb'.ne', inv_div] at h1
    have h2 : a * (1 - b / a) ≤ a * (Real.log a - Real.log b) := mul_le_mul_of_nonneg_left h1 ha
    have e : a * (1 - b / a) = a - b := by field_simp
    nlinarith

variable (V1 : Matrix T S1 ℂ) (V2 : Matrix T Unit ℂ)
  (hV1 : V1ᴴ * V1 = 1) (hV2 : V2ᴴ * V2 = 1) (hV12 : V1ᴴ * V2 = 0)
include hV1 hV2 hV12

lemma hV21 : V2ᴴ * V1 = 0 := by
  have := congrArg Matrix.conjTranspose hV12
  simpa [Matrix.conjTranspose_mul] using this

lemma blk_mul (X1 Y1 : Matrix S1 S1 ℂ) (X2 Y2 : Matrix Unit Unit ℂ) :
    (V1 * X1 * V1ᴴ + V2 * X2 * V2ᴴ) * (V1 * Y1 * V1ᴴ + V2 * Y2 * V2ᴴ) =
      V1 * (X1 * Y1) * V1ᴴ + V2 * (X2 * Y2) * V2ᴴ := by
  have h21 := hV21 V1 V2 hV1 hV2 hV12
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, mul_iso _ _ V1 hV1, mul_iso _ _ V2 hV2]
  have c1 : V1 * X1 * V1ᴴ * (V2 * Y2 * V2ᴴ) = 0 := by
    rw [show V1 * X1 * V1ᴴ * (V2 * Y2 * V2ᴴ) = V1 * X1 * (V1ᴴ * V2) * Y2 * V2ᴴ by
      simp only [Matrix.mul_assoc], hV12]; simp
  have c2 : V2 * X2 * V2ᴴ * (V1 * Y1 * V1ᴴ) = 0 := by
    rw [show V2 * X2 * V2ᴴ * (V1 * Y1 * V1ᴴ) = V2 * X2 * (V2ᴴ * V1) * Y1 * V1ᴴ by
      simp only [Matrix.mul_assoc], h21]; simp
  rw [c1, c2, add_zero, zero_add]

lemma blk_mulVec1 (M : Matrix S1 S1 ℂ) (X2 : Matrix Unit Unit ℂ) (x : S1 → ℂ) :
    (V1 * M * V1ᴴ + V2 * X2 * V2ᴴ) *ᵥ (V1 *ᵥ x) = V1 *ᵥ (M *ᵥ x) := by
  have h21 := hV21 V1 V2 hV1 hV2 hV12
  rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show V1 * M * V1ᴴ * V1 = V1 * M by rw [Matrix.mul_assoc, hV1, Matrix.mul_one],
    show V2 * X2 * V2ᴴ * V1 = 0 by rw [Matrix.mul_assoc, h21, Matrix.mul_zero],
    Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec]

lemma blk_mulVec2 (M : Matrix S1 S1 ℂ) (X2 : Matrix Unit Unit ℂ) (y : Unit → ℂ) :
    (V1 * M * V1ᴴ + V2 * X2 * V2ᴴ) *ᵥ (V2 *ᵥ y) = V2 *ᵥ (X2 *ᵥ y) := by
  rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show V2 * X2 * V2ᴴ * V2 = V2 * X2 by rw [Matrix.mul_assoc, hV2, Matrix.mul_one],
    show V1 * M * V1ᴴ * V2 = 0 by rw [Matrix.mul_assoc, hV12, Matrix.mul_zero],
    Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec]

lemma iso_inj {S : Type} [Fintype S] [DecidableEq S] (V : Matrix T S ℂ) (hV : Vᴴ * V = 1) (x : S → ℂ)
    (h : V *ᵥ x = 0) : x = 0 := by
  have := congrArg (fun z => Vᴴ *ᵥ z) h
  simp only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

theorem fre_blk_ge (M1 M2 : Matrix S1 S1 ℂ) (h1 : M1.IsHermitian) (h2 : M2.IsHermitian)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    finiteRelativeEntropy M1 M2 ≤
      finiteRelativeEntropy (V1 * M1 * V1ᴴ + V2 * sc (a : ℂ) * V2ᴴ)
        (V1 * M2 * V1ᴴ + V2 * sc (b : ℂ) * V2ᴴ) := by
  by_cases hK : LinearMap.ker (V1 * M2 * V1ᴴ + V2 * sc (b : ℂ) * V2ᴴ).mulVecLin ≤
      LinearMap.ker (V1 * M1 * V1ᴴ + V2 * sc (a : ℂ) * V2ᴴ).mulVecLin
  swap
  · unfold finiteRelativeEntropy; rw [if_neg hK]; exact le_top
  have hK1 : LinearMap.ker M2.mulVecLin ≤ LinearMap.ker M1.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have h3 := hK (show V1 *ᵥ x ∈ _ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blk_mulVec1 V1 V2 hV1 hV2 hV12, hx,
        Matrix.mulVec_zero])
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blk_mulVec1 V1 V2 hV1 hV2 hV12] at h3
    exact iso_inj V1 V2 hV1 hV2 hV12 V1 hV1 _ h3
  have hab : b = 0 → a = 0 := by
    intro hb0
    have h3 := hK (show V2 *ᵥ (fun _ => (1:ℂ)) ∈ _ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blk_mulVec2 V1 V2 hV1 hV2 hV12]
      have : sc (b : ℂ) *ᵥ (fun _ => (1:ℂ)) = 0 := by
        ext u; simp [sc, Matrix.mulVec, dotProduct, hb0]
      rw [this, Matrix.mulVec_zero])
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blk_mulVec2 V1 V2 hV1 hV2 hV12] at h3
    have h4 := congrFun (iso_inj V1 V2 hV1 hV2 hV12 V2 hV2 _ h3) ()
    simpa [sc, Matrix.mulVec, dotProduct] using h4
  have hsa : ∀ x : ℝ, (sc (x : ℂ)).IsHermitian := by
    intro x; rw [sc_alg]; ext i j; simp [Matrix.algebraMap_matrix_apply]
  have hlog : ∀ (M : Matrix S1 S1 ℂ) (hM : M.IsHermitian) (x : ℝ),
      cfc Real.log (V1 * M * V1ᴴ + V2 * sc (x : ℂ) * V2ᴴ) =
        V1 * cfc Real.log M * V1ᴴ + V2 * sc (Real.log x : ℂ) * V2ᴴ := by
    intro M hM x
    have hH : (V1 * M * V1ᴴ + V2 * sc (x : ℂ) * V2ᴴ).IsHermitian :=
      (Matrix.isHermitian_mul_mul_conjTranspose V1 hM).add
        (Matrix.isHermitian_mul_mul_conjTranspose V2 (hsa x))
    rw [cfc_blocks _ M (sc (x : ℂ)) V1 V2 hH hM (hsa x) (fun n => pow_blocks M (sc (x : ℂ)) V1 V2
      (by rw [hV1, Matrix.one_mul]) (by rw [hV2, Matrix.one_mul]) hV12 n) Real.log Real.log_zero]
    rw [sc_alg x, cfc_algebraMap, ← sc_alg]
  unfold finiteRelativeEntropy
  rw [if_pos hK1, if_pos hK, hlog M1 h1 a, hlog M2 h2 b, blk_mul V1 V2 hV1 hV2 hV12,
    blk_mul V1 V2 hV1 hV2 hV12]
  apply ENNReal.ofReal_le_ofReal
  have e : ∀ (X Y Z W : Matrix S1 S1 ℂ) (x y z w : Matrix Unit Unit ℂ),
      V1 * X * V1ᴴ + V2 * x * V2ᴴ - (V1 * Y * V1ᴴ + V2 * y * V2ᴴ) + (V1 * Z * V1ᴴ + V2 * z * V2ᴴ)
        - (V1 * W * V1ᴴ + V2 * w * V2ᴴ) =
      V1 * (X - Y + Z - W) * V1ᴴ + V2 * (x - y + z - w) * V2ᴴ := by
    intro X Y Z W x y z w
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; abel
  rw [e, Matrix.trace_add, tr_iso _ V1 hV1, tr_iso _ V2 hV2, Complex.add_re]
  have hs : (sc (a : ℂ) * sc (Real.log a : ℂ) - sc (a : ℂ) * sc (Real.log b : ℂ) + sc (b : ℂ)
      - sc (a : ℂ)).trace.re = a * Real.log a - a * Real.log b + b - a := by
    simp [sc, Matrix.trace, Matrix.mul_apply, Complex.mul_re]
  rw [hs]
  linarith [klein_sc a b ha hb hab]

end Block

/-! ## Trace-nonincreasing finite maps: completion by a scalar block -/
section TNI
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

def V1o (T : Type) [DecidableEq T] : Matrix (Option T) T ℂ := fun p a => if p = some a then 1 else 0
def V2o (T : Type) : Matrix (Option T) Unit ℂ := fun p _ => if p = none then 1 else 0

lemma V1o_iso : (V1o T)ᴴ * V1o T = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [V1o, Matrix.mul_apply, Matrix.one_apply]
  · simp [V1o, Matrix.mul_apply, Matrix.one_apply, h, Ne.symm h]

lemma V2o_iso : (V2o T)ᴴ * V2o T = 1 := by
  ext a b
  simp [V2o, Matrix.mul_apply, Fintype.sum_option]

lemma V12o : (V1o T)ᴴ * V2o T = 0 := by
  ext a b
  simp [V1o, V2o, Matrix.mul_apply, Fintype.sum_option]

def ext' (Γ : Matrix S S ℂ → Matrix T T ℂ) (Z : Matrix S S ℂ) : Matrix (Option T) (Option T) ℂ :=
  (V1o T) * Γ Z * (V1o T)ᴴ + (V2o T) * sc (Z.trace - (Γ Z).trace) * (V2o T)ᴴ

lemma ext'_ss (Γ : Matrix S S ℂ → Matrix T T ℂ) (Z : Matrix S S ℂ) (a b : T) :
    ext' Γ Z (some a) (some b) = Γ Z a b := by
  simp [ext', V1o, V2o, sc, Matrix.mul_apply, Fintype.sum_option]

lemma ext'_nn (Γ : Matrix S S ℂ → Matrix T T ℂ) (Z : Matrix S S ℂ) :
    ext' Γ Z none none = Z.trace - (Γ Z).trace := by
  simp [ext', V1o, V2o, sc, Matrix.mul_apply, Fintype.sum_option]

lemma ext'_sn (Γ : Matrix S S ℂ → Matrix T T ℂ) (Z : Matrix S S ℂ) (a : T) :
    ext' Γ Z (some a) none = 0 := by
  simp [ext', V1o, V2o, sc, Matrix.mul_apply, Fintype.sum_option]

lemma ext'_ns (Γ : Matrix S S ℂ → Matrix T T ℂ) (Z : Matrix S S ℂ) (b : T) :
    ext' Γ Z none (some b) = 0 := by
  simp [ext', V1o, V2o, sc, Matrix.mul_apply, Fintype.sum_option]

lemma tr_single1 (i j : S) : (Matrix.single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact Matrix.trace_single_eq_same _ _
  · exact Matrix.trace_single_eq_of_ne _ _ _ h

lemma ext'_tp (Γ : Matrix S S ℂ → Matrix T T ℂ) (i j : S) :
    (ext' Γ (Matrix.single i j 1)).trace = if i = j then 1 else 0 := by
  rw [ext', Matrix.trace_add, tr_iso _ _ V1o_iso, tr_iso _ _ V2o_iso, ← tr_single1 i j]
  simp [sc, Matrix.trace]

lemma ext'_lin (Γ : Matrix S S ℂ → Matrix T T ℂ)
    (hlin : ∀ X, Γ X = ∑ i, ∑ j, X i j • Γ (Matrix.single i j 1)) (Z : Matrix S S ℂ) :
    ext' Γ Z = ∑ i, ∑ j, Z i j • ext' Γ (Matrix.single i j 1) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  cases p with
  | none =>
    cases q with
    | none =>
      simp only [ext'_nn]
      have hZ : Z.trace = ∑ i, ∑ j, Z i j * (Matrix.single i j (1:ℂ)).trace := by
        simp_rw [tr_single1, mul_ite, mul_one, mul_zero]
        simp [Matrix.trace, Finset.sum_ite_eq]
      rw [hZ, hlin Z, Matrix.trace_sum]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    | some b => simp only [ext'_ns, mul_zero, Finset.sum_const_zero]
  | some a =>
    cases q with
    | none => simp only [ext'_sn, mul_zero, Finset.sum_const_zero]
    | some b =>
      simp only [ext'_ss]
      rw [hlin Z]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

lemma choi_ext' (Γ : Matrix S S ℂ → Matrix T T ℂ)
    (hC : (Matrix.of fun p q : S × T => Γ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef)
    (hN : (1 - Matrix.of fun p q : S => (Γ (Matrix.single p q 1)).trace).PosSemidef) :
    (Matrix.of fun p q : S × Option T => ext' Γ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef := by
  set C := Matrix.of fun p q : S × T => Γ (Matrix.single p.1 q.1 1) p.2 q.2
  set N := (1 - Matrix.of fun p q : S => (Γ (Matrix.single p q 1)).trace)
  let W1 : Matrix (S × Option T) (S × T) ℂ :=
    Matrix.of fun x y => if x.1 = y.1 ∧ x.2 = some y.2 then 1 else 0
  let W2 : Matrix (S × Option T) S ℂ := Matrix.of fun x q => if x.1 = q ∧ x.2 = none then 1 else 0
  have e : (Matrix.of fun p q : S × Option T => ext' Γ (Matrix.single p.1 q.1 1) p.2 q.2) =
      W1 * C * W1ᴴ + W2 * N * W2ᴴ := by
    ext ⟨p, o⟩ ⟨q, o'⟩
    cases o <;> cases o' <;>
      simp [W1, W2, C, N, Matrix.mul_apply, Fintype.sum_prod_type, ext'_ss, ext'_nn, ext'_sn,
        ext'_ns, Matrix.one_apply, tr_single1, Matrix.sub_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite (starRingEnd ℂ),
        map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [e]
  exact (hC.mul_mul_conjTranspose_same W1).add (hN.mul_mul_conjTranspose_same W2)

lemma hN_of (Γ : Matrix S S ℂ → Matrix T T ℂ)
    (hlin : ∀ X, Γ X = ∑ i, ∑ j, X i j • Γ (Matrix.single i j 1))
    (hC : (Matrix.of fun p q : S × T => Γ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef)
    (hTNI : ∀ Z : Matrix S S ℂ, Z.PosSemidef → ∃ α : ℝ, 0 ≤ α ∧ Z.trace - (Γ Z).trace = α) :
    (1 - Matrix.of fun p q : S => (Γ (Matrix.single p q 1)).trace).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_one.sub
    have hH := hC.isHermitian
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.trace, Matrix.diag, star_sum]
    apply Finset.sum_congr rfl
    intro a _
    have := congrFun (congrFun hH (p, a)) (q, a)
    simpa [Matrix.conjTranspose_apply] using this
  · intro w
    obtain ⟨α, hα, he⟩ := hTNI (Matrix.vecMulVec (star w) w) (Matrix.posSemidef_vecMulVec_star_self w)
    have h1 : star w ⬝ᵥ ((1 - Matrix.of fun p q : S => (Γ (Matrix.single p q 1)).trace) *ᵥ w) =
        (Matrix.vecMulVec (star w) w).trace - (Γ (Matrix.vecMulVec (star w) w)).trace := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      congr 1
      rw [hlin (Matrix.vecMulVec (star w) w)]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec,
        Matrix.of_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      simp only [Pi.star_apply]; ring
    rw [h1, he]
    exact Complex.zero_le_real.mpr hα

theorem fdpi_tni (h4 : EQ4) [Nonempty S] (Γ : Matrix S S ℂ → Matrix T T ℂ)
    (hlin : ∀ X, Γ X = ∑ i, ∑ j, X i j • Γ (Matrix.single i j 1))
    (hC : (Matrix.of fun p q : S × T => Γ (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef)
    (hTNI : ∀ Z : Matrix S S ℂ, Z.PosSemidef → ∃ α : ℝ, 0 ≤ α ∧ Z.trace - (Γ Z).trace = α)
    (A B : Matrix S S ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hGA : (Γ A).IsHermitian) (hGB : (Γ B).IsHermitian) :
    finiteRelativeEntropy (Γ A) (Γ B) ≤ finiteRelativeEntropy A B := by
  obtain ⟨a, ha, hae⟩ := hTNI A hA
  obtain ⟨b, hb, hbe⟩ := hTNI B hB
  have h1 := fre_blk_ge (V1o T) (V2o T) V1o_iso V2o_iso V12o (Γ A) (Γ B) hGA hGB a b ha hb
  have hA' : ext' Γ A = (V1o T) * Γ A * (V1o T)ᴴ + (V2o T) * sc (a : ℂ) * (V2o T)ᴴ := by rw [ext', hae]
  have hB' : ext' Γ B = (V1o T) * Γ B * (V1o T)ᴴ + (V2o T) * sc (b : ℂ) * (V2o T)ᴴ := by rw [ext', hbe]
  rw [← hA', ← hB'] at h1
  exact h1.trans (fdpi_tp h4 (ext' Γ) (ext'_lin Γ hlin) (choi_ext' Γ hC (hN_of Γ hlin hC hTNI))
    (ext'_tp Γ) A B hA hB)

end TNI

end RadiusFiniteDPI

end

end C3aPart
noncomputable section

namespace InvariantRadius

open Filter MeasureTheory Topology
open scoped ENNReal NNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass NuclearExpansion State traceSize traceClosure)
open QAlgorithms.Papers.Independent.Gap48.P18

attribute [local instance] Classical.propDecidable Classical.decEq

/-- `NucRep X w`: the matrix `X` is a sum `∑ₐ |Lₐ⟩⟨Rₐ|` over a countable index set, with total weight
`∑ₐ ‖Lₐ‖‖Rₐ‖ = w`. -/
private def NucRep {I : Type} (X : Matrix I I ℂ) (w : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (L R : ι → Hilbert I),
    HasSum (fun a => ‖L a‖ * ‖R a‖) w ∧ ∀ i j, HasSum (fun a => L a i * star (R a j)) (X i j)

/-- A representation of weight `w` bounds the trace size by `w`: re-index it by `ℕ`. -/
private lemma rep_traceSize {I : Type} {X : Matrix I I ℂ} {w : ℝ} (h : NucRep X w) :
    traceSize X ≤ ENNReal.ofReal w := by
  obtain ⟨ι, hι, L, R, hw, hX⟩ := h
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  have key1 : (fun n => ‖Function.extend g L 0 n‖ * ‖Function.extend g R 0 n‖) =
      Function.extend g (fun a => ‖L a‖ * ‖R a‖) 0 := by
    funext n
    by_cases hn : ∃ a, g a = n
    · obtain ⟨a, rfl⟩ := hn
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  have key2 : ∀ i j, (fun n => (Function.extend g L 0 n) i * star ((Function.extend g R 0 n) j)) =
      Function.extend g (fun a => L a i * star (R a j)) 0 := by
    intro i j
    funext n
    by_cases hn : ∃ a, g a = n
    · obtain ⟨a, rfl⟩ := hn
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  let e : NuclearExpansion X :=
    { left := Function.extend g L 0
      right := Function.extend g R 0
      summable := by
        rw [key1]
        exact (summable_extend_zero hg).mpr hw.summable
      coefficients := by
        intro i j
        rw [key2 i j, tsum_extend_zero hg]
        exact (hX i j).tsum_eq.symm }
  refine (iInf_le _ e).trans (le_of_eq ?_)
  congr 1
  show ∑' n, ‖Function.extend g L 0 n‖ * ‖Function.extend g R 0 n‖ = w
  rw [key1, tsum_extend_zero hg]
  exact hw.tsum_eq

private lemma rep_add {I : Type} {X Y : Matrix I I ℂ} {w v : ℝ} (hX : NucRep X w) (hY : NucRep Y v) :
    NucRep (X + Y) (w + v) := by
  obtain ⟨ι₁, hι₁, L₁, R₁, hw, hX⟩ := hX
  obtain ⟨ι₂, hι₂, L₂, R₂, hv, hY⟩ := hY
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim L₁ L₂, Sum.elim R₁ R₂, ?_, fun i j => ?_⟩
  · exact HasSum.sum (f := fun a => ‖Sum.elim L₁ L₂ a‖ * ‖Sum.elim R₁ R₂ a‖) hw hv
  · exact HasSum.sum (f := fun a => Sum.elim L₁ L₂ a i * star (Sum.elim R₁ R₂ a j)) (hX i j) (hY i j)

/-- A nuclear expansion is a representation with the same weight. -/
private lemma rep_of_expansion {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    NucRep X (∑' n, ‖e.left n‖ * ‖e.right n‖) := by
  refine ⟨ℕ, inferInstance, e.left, e.right, e.summable.hasSum, fun i j => ?_⟩
  rw [e.coefficients i j]
  have h : Summable fun a => e.left a i * star (e.right a j) := by
    refine Summable.of_norm_bounded e.summable fun a => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (e.left a) i)
      (lp.norm_apply_le_norm (by norm_num) (e.right a) j) (norm_nonneg _) (norm_nonneg _)
  exact h.hasSum

/-- Subadditivity of the trace norm. -/
private lemma traceSize_add_le {I : Type} (X Y : Matrix I I ℂ) :
    traceSize (X + Y) ≤ traceSize X + traceSize Y := by
  have key : ∀ (eX : NuclearExpansion X) (eY : NuclearExpansion Y), traceSize (X + Y) ≤
      ENNReal.ofReal (∑' n, ‖eX.left n‖ * ‖eX.right n‖) +
        ENNReal.ofReal (∑' n, ‖eY.left n‖ * ‖eY.right n‖) := by
    intro eX eY
    refine (rep_traceSize (rep_add (rep_of_expansion eX) (rep_of_expansion eY))).trans ?_
    rw [ENNReal.ofReal_add (tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  show traceSize (X + Y) ≤
    (⨅ e : NuclearExpansion X, ENNReal.ofReal (∑' n, ‖e.left n‖ * ‖e.right n‖)) +
      ⨅ e : NuclearExpansion Y, ENNReal.ofReal (∑' n, ‖e.left n‖ * ‖e.right n‖)
  rw [ENNReal.iInf_add]
  refine le_iInf fun eX => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun eY => key eX eY

private lemma rep_neg {I : Type} {X : Matrix I I ℂ} {w : ℝ} (hX : NucRep X w) : NucRep (-X) w := by
  obtain ⟨ι, hι, L, R, hw, hX⟩ := hX
  refine ⟨ι, hι, fun a => -L a, R, ?_, fun i j => ?_⟩
  · simpa using hw
  · have h := (hX i j).neg
    simpa [neg_mul] using h

/-- Symmetry of the trace norm under negation. -/
private lemma traceSize_neg {I : Type} (X : Matrix I I ℂ) : traceSize (-X) = traceSize X := by
  have key : ∀ Y : Matrix I I ℂ, traceSize (-Y) ≤ traceSize Y := by
    intro Y
    show traceSize (-Y) ≤ ⨅ e : NuclearExpansion Y, ENNReal.ofReal (∑' n, ‖e.left n‖ * ‖e.right n‖)
    exact le_iInf fun e => rep_traceSize (rep_neg (rep_of_expansion e))
  refine le_antisymm (key X) ?_
  have h := key (-X)
  rwa [neg_neg] at h

private lemma traceSize_sub_comm {I : Type} (A B : Matrix I I ℂ) :
    traceSize (A - B) = traceSize (B - A) := by
  rw [← neg_sub B A, traceSize_neg]

private lemma traceSize_sub_le {I : Type} (A B C : Matrix I I ℂ) :
    traceSize (A - C) ≤ traceSize (A - B) + traceSize (B - C) := by
  rw [← sub_add_sub_cancel A B C]
  exact traceSize_add_le _ _

private theorem entry_norm_le_traceSize {I : Type} (M : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖M i j‖ ≤ traceSize M := by
  refine le_iInf fun e => ENNReal.ofReal_le_ofReal ?_
  rw [e.coefficients i j]
  have hle (n : ℕ) : ‖e.left n i * star (e.right n j)‖ ≤ ‖e.left n‖ * ‖e.right n‖ := by
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (e.left n) i)
      (lp.norm_apply_le_norm (by norm_num) (e.right n) j) (norm_nonneg _) (norm_nonneg _)
  have hs := e.summable.of_nonneg_of_le (fun n => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hle hs e.summable)

private theorem state_ball_open {I : Type} (rho : State I) {r : ℝ} (hr : 0 < r) :
    IsOpen {sigma : State I | traceSize (sigma.coefficients - rho.coefficients) < ENNReal.ofReal r} :=
  TopologicalSpace.GenerateOpen.basic _ ⟨rho, r, hr, rfl⟩

private theorem traceSize_zero {I : Type} : traceSize (0 : Matrix I I ℂ) = 0 := by
  have h : NucRep (0 : Matrix I I ℂ) 0 := by
    refine ⟨ℕ, inferInstance, fun _ => 0, fun _ => 0, ?_, fun i j => ?_⟩ <;> simp
  exact nonpos_iff_eq_zero.mp (by simpa using rep_traceSize h)

private theorem continuous_coeff {I : Type} : Continuous (State.coefficients : State I → Matrix I I ℂ) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_iff_continuousAt.mpr fun rho => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro eps heps
  have hzero : traceSize (rho.coefficients - rho.coefficients) < ENNReal.ofReal eps := by
    simp [traceSize_zero, ENNReal.ofReal_pos, heps]
  filter_upwards [(state_ball_open rho heps).mem_nhds hzero] with sigma hsigma
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff heps).mp
    ((entry_norm_le_traceSize (sigma.coefficients - rho.coefficients) i j).trans_lt hsigma)

private theorem state_induced {I : Type} [Countable I] :
    (inferInstance : TopologicalSpace (State I)) = TopologicalSpace.induced State.coefficients inferInstance := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp continuous_coeff
  · let original : TopologicalSpace (State I) := inferInstance
    let coefficientTopology := TopologicalSpace.induced (State.coefficients : State I → Matrix I I ℂ) inferInstance
    change coefficientTopology ≤ original
    apply le_generateFrom
    rintro _ ⟨rho, r, hr, rfl⟩
    let : TopologicalSpace (State I) := coefficientTopology
    let : FirstCountableTopology (State I) :=
      TopologicalSpace.firstCountableTopology_induced (State I) (I → I → ℂ) State.coefficients
    rw [← isClosed_compl_iff]
    apply IsSeqClosed.isClosed
    intro seq sigma hmem hseq
    by_contra! hsig
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hsig
    have hcoeff := (continuous_induced_dom : Continuous (State.coefficients : State I → Matrix I I ℂ)).continuousAt.tendsto.comp hseq
    have htrace := BosonicLearn.density_tendsto_of_entrywise (fun n => (seq n).coefficients)
      sigma.coefficients (fun n => (seq n).density) sigma.density
      (fun i j => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcoeff i)) j)
    have hsum := htrace.add (tendsto_const_nhds (x := traceSize (sigma.coefficients - rho.coefficients)))
    simp only [zero_add] at hsum
    obtain ⟨n, hn⟩ := (hsum.eventually_lt_const hsig).exists
    exact hmem n ((traceSize_sub_le _ _ _).trans_lt hn)

private theorem state_secondCountable {I : Type} [Countable I] : SecondCountableTopology (State I) := by
  have h : @SecondCountableTopology (State I)
      (TopologicalSpace.induced (Y := I → I → ℂ) State.coefficients inferInstance) :=
    TopologicalSpace.secondCountableTopology_induced (State I) (I → I → ℂ) State.coefficients
  exact Eq.mp (congrArg (@SecondCountableTopology (State I)) (state_induced (I := I)).symm) h

private theorem state_ext {I : Type} {a b : State I} (h : a.coefficients = b.coefficients) : a = b := by
  cases a; cases b; cases h; rfl

private theorem state_t1 {I : Type} [Countable I] : T1Space (State I) := by
  have hinj : Function.Injective (State.coefficients : State I → Matrix I I ℂ) := by
    intro a b h
    cases a; cases b; cases h; rfl
  exact (show Topology.IsEmbedding (State.coefficients : State I → Matrix I I ℂ) from
    ⟨⟨state_induced⟩, hinj⟩).t1Space

/-- A finite list of signals with nonnegative weights of total mass one. -/
private structure Ensemble {I : Type} (A : Set (State I)) where
  n : ℕ
  signal : Fin n → State I
  weight : Fin n → ℝ≥0
  normalized : ∑ i, weight i = 1
  valid : ∀ i, signal i ∈ A

private def Ensemble.law {I : Type} {A : Set (State I)} (e : Ensemble A) : Measure (State I) :=
  ∑ i, (e.weight i : ℝ≥0∞) • Measure.dirac (e.signal i)

private theorem Ensemble.prob {I : Type} {A : Set (State I)} (e : Ensemble A) :
    IsProbabilityMeasure e.law := by
  constructor
  simp [Ensemble.law, ← ENNReal.ofNNReal_finsetSum, e.normalized]

private theorem Ensemble.support {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    e.law.support ⊆ Set.range e.signal := by
  let := state_t1 (I := I)
  apply Measure.support_subset_of_isClosed (Set.finite_range _).isClosed
  change ∀ᵐ x ∂e.law, x ∈ Set.range e.signal
  unfold Ensemble.law
  rw [ae_finsetSum_measure_iff]
  intro i _
  exact Measure.ae_smul_measure (by simp : ∀ᵐ x ∂Measure.dirac (e.signal i), x ∈ Set.range e.signal) _

private theorem Ensemble.onA {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    FiniteEnsembleOn ⟨e.law, e.prob⟩ A :=
  ⟨(Set.finite_range _).subset e.support, e.support.trans (Set.range_subset_iff.mpr e.valid)⟩

private theorem law_integral {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A)
    (f : State I → ℂ) : ∫ x, f x ∂e.law = ∑ i, (e.weight i : ℝ) • f (e.signal i) := by
  let := state_t1 (I := I)
  rw [Ensemble.law, integral_finsetSum_measure]
  · simp [NNReal.smul_def]
  · intro i _
    by_cases hi : e.weight i = 0
    · simp [hi]
    · exact (integrable_smul_measure (by simpa using hi) ENNReal.coe_ne_top).2
        (integrable_dirac (by simp))

private theorem law_lintegral {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A)
    (f : State I → ℝ≥0∞) : ∫⁻ x, f x ∂e.law = ∑ i, (e.weight i : ℝ≥0∞) * f (e.signal i) := by
  let := state_t1 (I := I)
  rw [Ensemble.law, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private def Ensemble.avg {I : Type} {A : Set (State I)} (e : Ensemble A) : Matrix I I ℂ :=
  ∑ i, (e.weight i : ℝ) • (e.signal i).coefficients

private theorem Ensemble.mean_eq {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    meanCoefficients e.law = e.avg := by
  ext i j
  simpa [meanCoefficients, Ensemble.avg, Matrix.sum_apply] using
    law_integral e (fun x => x.coefficients i j)

private theorem Ensemble.mem_convexHull {I : Type} {A : Set (State I)} (e : Ensemble A) :
    e.avg ∈ convexHull ℝ (State.coefficients '' A) := by
  exact mem_convexHull_of_exists_fintype (fun i => (e.weight i : ℝ))
    (fun i => (e.signal i).coefficients) (by simp) (by exact_mod_cast e.normalized)
    (fun i => ⟨e.signal i, e.valid i, rfl⟩) rfl

private theorem ensemble_of_measure {I : Type} [Countable I] {A : Set (State I)}
    (mu : MeasureTheory.ProbabilityMeasure (State I)) (hmu : FiniteEnsembleOn mu A) :
    ∃ e : Ensemble A, e.law = (mu : Measure (State I)) := by
  let := state_t1 (I := I)
  let := state_secondCountable (I := I)
  let s := hmu.1.toFinset
  have hs : (s : Set (State I)) = (mu : Measure (State I)).support := hmu.1.coe_toFinset
  have hm : (mu : Measure (State I)) = ∑ x ∈ s, (mu : Measure (State I)) {x} • Measure.dirac x :=
    Measure.ae_mem_finset_iff.mp (show ∀ᵐ x ∂(mu : Measure (State I)), x ∈ (s : Set (State I)) by
      rw [hs]
      exact (mu : Measure (State I)).support_mem_ae)
  let equiv : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let signal : Fin s.card → State I := fun k => (equiv.symm k).val
  let weight : Fin s.card → ℝ≥0 := fun k => ((mu : Measure (State I)) {signal k}).toNNReal
  have hw (k) : (weight k : ℝ≥0∞) = (mu : Measure (State I)) {signal k} :=
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hsum : (∑ k, (weight k : ℝ≥0∞) • Measure.dirac (signal k)) = (mu : Measure (State I)) := by
    simp_rw [hw]
    calc
      _ = ∑ x : s, (mu : Measure (State I)) {x.val} • Measure.dirac x.val := equiv.symm.sum_comp _
      _ = _ := (Finset.sum_coe_sort s (fun x => (mu : Measure (State I)) {x} • Measure.dirac x)).trans hm.symm
  have hn : (∑ k, weight k) = 1 := by
    apply ENNReal.coe_injective
    change ((∑ k, weight k : ℝ≥0) : ℝ≥0∞) = 1
    rw [ENNReal.ofNNReal_finsetSum]
    have h := congrArg (fun m : Measure (State I) => m Set.univ) hsum
    simpa only [Measure.finsetSum_apply, MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, measure_univ] using h
  refine ⟨⟨s.card, signal, weight, hn, fun k => hmu.2 ?_⟩, hsum⟩
  rw [← hs]
  exact (equiv.symm k).property

private def Ensemble.info {I : Type} {A : Set (State I)} (e : Ensemble A) : ℝ≥0∞ :=
  ∑ i, (e.weight i : ℝ≥0∞) *
    QAlgorithms.Papers.Independent.Frontier18.P07.extendedRelativeEntropyNats (e.signal i).coefficients e.avg

private theorem Ensemble.info_eq {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    measureHolevo e.law = e.info := by
  unfold measureHolevo Ensemble.info
  rw [e.mean_eq, law_lintegral]

private theorem capacity_eq_ensembles {I : Type} [Countable I] (A : Set (State I)) :
    setChiCapacity A = ⨆ e : Ensemble A, e.info := by
  apply le_antisymm
  · refine iSup_le fun mu => ?_
    obtain ⟨e, he⟩ := ensemble_of_measure mu.val mu.property
    rw [← he, e.info_eq]
    exact le_iSup _ e
  · refine iSup_le fun e => ?_
    rw [← e.info_eq]
    exact le_iSup (fun mu : {mu : ProbabilityMeasure (State I) // FiniteEnsembleOn mu A} =>
      measureHolevo (mu.val : Measure (State I))) ⟨⟨e.law, e.prob⟩, e.onA⟩

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open Matrix
open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy extendedRelativeEntropyNats)
open RadiusFiniteContinuity (W W_re_nonneg W_eq_re ker_iff fre_val fre_lsc)
open RadiusFiniteDPI (klein_sc)

private def compress {I : Type} (s : Finset I) (M : Matrix I I ℂ) : Matrix s s ℂ :=
  M.submatrix Subtype.val Subtype.val

private theorem compress_psd {I : Type} (s : Finset I) {M : Matrix I I ℂ}
    (hM : RadiusPositiveArrays.PSDForms M) : (compress s M).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    exact (RadiusPositiveArrays.psd_herm hM b.val a.val).symm
  · intro x
    set z : I → ℂ := fun j => if h : j ∈ s then x ⟨j, h⟩ else 0
    have hq : star x ⬝ᵥ (compress s M *ᵥ x) =
        ∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j := by
      simp only [dotProduct, Matrix.mulVec, compress, Matrix.submatrix_apply, Finset.mul_sum]
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [z, a.2, b.2, dif_pos, Pi.star_apply, Subtype.coe_eta]
      ring
    rw [hq]
    have h := hM s z
    exact Complex.le_def.mpr ⟨by simpa using h.2, by simpa using h.1.symm⟩

private theorem trace_compress {I : Type} (s : Finset I) (M : Matrix I I ℂ) :
    (compress s M).trace.re = ∑ i ∈ s, (M i i).re := by
  simp only [compress, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Complex.re_sum]
  exact Finset.sum_coe_sort s (fun i : I => (M i i).re)

private theorem compress_tendsto {I : Type} (s : Finset I) {M : ℕ → Matrix I I ℂ} {X : Matrix I I ℂ}
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (X i j))) :
    Tendsto (fun n => compress s (M n)) atTop (𝓝 (compress s X)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i.val j.val

private theorem finiteD_self {F : Type} [Fintype F] [DecidableEq F] (X : Matrix F F ℂ) :
    finiteRelativeEntropy X X = 0 := by
  simp [finiteRelativeEntropy]

set_option maxHeartbeats 1200000 in
private theorem finiteD_compress_mono {I : Type} {s t : Finset I} (hst : s ⊆ t)
    {X Y : Matrix I I ℂ} (hX : RadiusPositiveArrays.PSDForms X) (hY : RadiusPositiveArrays.PSDForms Y) :
    finiteRelativeEntropy (compress s X) (compress s Y) ≤
      finiteRelativeEntropy (compress t X) (compress t Y) := by
  by_cases ht : t.Nonempty
  · let : Nonempty t := ht.to_subtype
    let E : s ↪ t := ⟨fun i => ⟨i.val, hst i.property⟩, fun _ _ h => Subtype.ext (congrArg (fun p : t => p.val) h)⟩
    let f (Z : Matrix t t ℂ) : Matrix s s ℂ := Z.submatrix E E
    have hlin (Z : Matrix t t ℂ) : f Z = ∑ i, ∑ j, Z i j • f (Matrix.single i j 1) := by
      ext a b
      simp only [f, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_eq_single (E a)]
      · simpa only [Finset.mem_univ, if_true, if_pos rfl] using (Finset.sum_ite_eq' Finset.univ (E b) (Z (E a))).symm
      · intro i _ hi
        simp [hi]
      · simp
    have hchoi : (Matrix.of fun p q : t × s => f (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef := by
      let v : (t × s) → ℂ := fun p => if p.1 = E p.2 then 1 else 0
      have he : (Matrix.of fun p q : t × s => f (Matrix.single p.1 q.1 1) p.2 q.2) = vecMulVec v (star v) := by
        ext p q
        by_cases hp : p.1 = E p.2 <;> by_cases hq : q.1 = E q.2 <;>
          simp [f, v, Matrix.single_apply, hp, hq, vecMulVec]
      rw [he]
      exact Matrix.posSemidef_vecMulVec_self_star v
    have hTNI (Z : Matrix t t ℂ) (hZ : Z.PosSemidef) :
        ∃ α : ℝ, 0 ≤ α ∧ Z.trace - (f Z).trace = α := by
      have hfZ : (f Z).PosSemidef := hZ.submatrix _
      refine ⟨Z.trace.re - (f Z).trace.re, ?_, ?_⟩
      · rw [sub_nonneg]
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, f, Matrix.submatrix_apply]
        rw [← Finset.sum_map Finset.univ E (fun i => (Z i i).re)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          (Complex.nonneg_iff.mp (hZ.diag_nonneg (i := i))).1
      · apply Complex.ext
        · simp
        · have ha := (Complex.nonneg_iff.mp hZ.trace_nonneg).2
          have hb := (Complex.nonneg_iff.mp hfZ.trace_nonneg).2
          simp [← ha, ← hb]
    have hXt := compress_psd t hX
    have hYt := compress_psd t hY
    have hXs : (f (compress t X)).IsHermitian := (hXt.submatrix E).isHermitian
    have hYs : (f (compress t Y)).IsHermitian := (hYt.submatrix E).isHermitian
    change finiteRelativeEntropy (f (compress t X)) (f (compress t Y)) ≤ _
    exact RadiusFiniteDPI.fdpi_tni (S := t) (T := s) SimpleSSA.Monotone.eq_4 f hlin hchoi hTNI
      (compress t X) (compress t Y) hXt hYt hXs hYs
  · have hse : IsEmpty s := ⟨fun i => ht ⟨i.val, hst i.property⟩⟩
    have he : compress s X = compress s Y := Subsingleton.elim _ _
    rw [he, finiteD_self]
    exact bot_le

private theorem extendedD_lsc {I : Type} {X Y : ℕ → Matrix I I ℂ} {A B : Matrix I I ℂ}
    (hX : ∀ n, RadiusPositiveArrays.PSDForms (X n)) (hY : ∀ n, RadiusPositiveArrays.PSDForms (Y n))
    (hA : RadiusPositiveArrays.PSDForms A) (hB : RadiusPositiveArrays.PSDForms B)
    (htX : ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (A i j)))
    (htY : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (B i j))) :
    extendedRelativeEntropyNats A B ≤ liminf (fun n => extendedRelativeEntropyNats (X n) (Y n)) atTop := by
  refine iSup_le fun s => (fre_lsc (fun n => compress_psd s (hX n)) (fun n => compress_psd s (hY n))
    (compress_psd s hA) (compress_psd s hB) (compress_tendsto s htX) (compress_tendsto s htY)).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun t =>
    finiteRelativeEntropy (compress t (X n)) (compress t (Y n))) s)

private theorem extendedD_tendsto {I : Type} (A B : Matrix I I ℂ)
    (hA : RadiusPositiveArrays.PSDForms A) (hB : RadiusPositiveArrays.PSDForms B) :
    Tendsto (fun s : Finset I => finiteRelativeEntropy (compress s A) (compress s B))
      atTop (𝓝 (extendedRelativeEntropyNats A B)) :=
  tendsto_atTop_iSup fun _ _ h => finiteD_compress_mono h hA hB

private theorem radius_col_normSq {F : Type} [Fintype F] [DecidableEq F] {U : Matrix F F ℂ} (hU : U ∈ unitary (Matrix F F ℂ)) (j : F) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix F F ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem radius_row_normSq {F : Type} [Fintype F] [DecidableEq F] {U : Matrix F F ℂ} (hU : U ∈ unitary (Matrix F F ℂ)) (i : F) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix F F ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private def trD {F : Type} [Fintype F] [DecidableEq F] (X Y : Matrix F F ℂ) : ℝ :=
  (X * cfc Real.log X - X * cfc Real.log Y + Y - X).trace.re

private theorem trD_trace_lower {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (k : ℝ) (hk : 0 < k) : Real.log k * X.trace.re + (1 - k) * Y.trace.re ≤ trD X Y := by
  let U : Matrix F F ℂ := hX.isHermitian.eigenvectorUnitary
  have hXeq : X = U * diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) * star U :=
    hX.isHermitian.spectral_theorem
  let w (i j : F) : ℝ := Complex.normSq
    ((star U * (hY.isHermitian.eigenvectorUnitary : Matrix F F ℂ)) i j)
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  have hz : ∀ j, y j = 0 → W X Y hY.isHermitian j j = 0 :=
    (ker_iff X Y hX hY.isHermitian).mp hK
  let C := star U * (hY.isHermitian.eigenvectorUnitary : Matrix F F ℂ)
  have hC : C ∈ unitary (Matrix F F ℂ) := (unitary _).mul_mem
    (Unitary.star_mem hX.isHermitian.eigenvectorUnitary.2) hY.isHermitian.eigenvectorUnitary.2
  have hsumY (j : F) : ∑ i, w i j = 1 := radius_col_normSq hC j
  have hsumX (i : F) : ∑ j, w i j = 1 := radius_row_normSq hC i
  have hdiag j : (W X Y hY.isHermitian j j).re = ∑ i, x i * w i j := by
    let V : Matrix F F ℂ := hY.isHermitian.eigenvectorUnitary
    have he : W X Y hY.isHermitian = star C * diagonal (RCLike.ofReal ∘ x) * C := by
      unfold W
      change star V * X * V = _
      calc
        star V * X * V = star V * (U * diagonal (RCLike.ofReal ∘ x) * star U) * V := by
          rw [← hXeq]
        _ = _ := by simp only [C, V, star_mul, star_star, mul_assoc]
    rw [he, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change ((starRingEnd ℂ (C i j) * (x i : ℂ)) * C i j).re = _
    rw [mul_comm _ (x i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsupp i j (hj : y j = 0) (hw : w i j ≠ 0) : x i = 0 := by
    have he := hdiag j
    rw [hz j hj, Complex.zero_re] at he
    have hnon (k : F) : 0 ≤ x k * w k j := mul_nonneg (hX.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
    have h := Finset.single_le_sum (f := fun k => x k * w k j) (fun k _ => hnon k) (Finset.mem_univ i)
    rw [← he] at h
    exact (mul_eq_zero.mp (h.antisymm (hnon i))).resolve_right hw
  have hlogX : (X * cfc Real.log X).trace.re = ∑ i, x i * Real.log (x i) := by
    rw [RadiusFiniteContinuity.re_tr_mul_cfc X X hX.isHermitian, W, RadiusFiniteContinuity.Ustar_B_U X hX.isHermitian]
    simp [x, Function.comp_def]
  have htraceX : X.trace.re = ∑ i, x i := by
    simpa [Complex.re_sum, x, Function.comp_def] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have htraceY : Y.trace.re = ∑ j, y j := by
    simpa [Complex.re_sum, y, Function.comp_def] using congrArg Complex.re hY.isHermitian.trace_eq_sum_eigenvalues
  have hterm (i j : F) : (Real.log k * x i + (1 - k) * y j) * w i j ≤
      (x i * Real.log (x i) - x i * Real.log (y j) + y j - x i) * w i j := by
    by_cases hw : w i j = 0
    · simp [hw]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    by_cases hj : y j = 0
    · simp [hj, hsupp i j hj hw]
    have h := klein_sc (x i) (k * y j) (hX.eigenvalues_nonneg i)
      (mul_nonneg hk.le (hY.eigenvalues_nonneg j)) (fun hh => False.elim ((mul_ne_zero hk.ne' hj) hh))
    rw [Real.log_mul hk.ne' hj] at h
    nlinarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hterm i j
  have row (g : F → ℝ) : (∑ j, ∑ i, g i * w i j) = ∑ i, g i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsumX, mul_one]
  have col (g : F → ℝ) : (∑ j, ∑ i, g j * w i j) = ∑ j, g j := by
    simp_rw [← Finset.mul_sum, hsumY, mul_one]
  rw [trD, fre_val, hlogX, RadiusFiniteContinuity.re_tr_mul_cfc X Y hY.isHermitian, htraceX, htraceY]
  simp_rw [hdiag, Finset.sum_mul]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  rw [row (fun i => Real.log k * x i), col (fun j => 1 * y j), col (fun j => k * y j),
    row (fun i => x i * Real.log (x i)), col y, row x] at h
  simp only [one_mul, ← Finset.mul_sum] at h
  rw [sub_mul, one_mul]
  simpa only [mul_right_comm] using h

private theorem trD_nonneg {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) : 0 ≤ trD X Y := by
  simpa using trD_trace_lower hX hY hK 1 zero_lt_one

private theorem finiteD_trace_lower {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (k : ℝ) (hk : 0 < k) :
    ENNReal.ofReal (Real.log k * X.trace.re + (1 - k) * Y.trace.re) ≤ finiteRelativeEntropy X Y := by
  unfold finiteRelativeEntropy
  split
  · exact ENNReal.ofReal_le_ofReal (trD_trace_lower hX hY ‹_› k hk)
  · exact le_top

private theorem finite_average_kernel {F K : Type} [Fintype F] [DecidableEq F] [Fintype K]
    {X : K → Matrix F F ℂ} {w : K → ℝ≥0}
    (hX : ∀ i, (X i).PosSemidef) {i : K} (hi : w i ≠ 0) :
    LinearMap.ker (∑ j, (w j : ℝ) • X j).mulVecLin ≤ LinearMap.ker (X i).mulVecLin := by
  intro v hv
  have hv0 : (∑ j, (w j : ℝ) • X j) *ᵥ v = 0 := hv
  change X i *ᵥ v = 0
  rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff (hX i)]
  have hz : star v ⬝ᵥ ((∑ j, (w j : ℝ) • X j) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul] at hz
  have hr := congrArg Complex.re hz
  simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
  have hp (j : K) := Complex.nonneg_iff.mp ((hX j).dotProduct_mulVec_nonneg v)
  have hterm (j : K) : 0 ≤ (w j : ℝ) * (star v ⬝ᵥ (X j *ᵥ v)).re :=
    mul_nonneg (w j).2 (hp j).1
  have hz' := Finset.single_le_sum (f := fun j => (w j : ℝ) * (star v ⬝ᵥ (X j *ᵥ v)).re)
    (fun j _ => hterm j) (Finset.mem_univ i)
  rw [hr] at hz'
  have hprod := hz'.antisymm (hterm i)
  have hwi : (w i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact Complex.ext ((mul_eq_zero.mp hprod).resolve_left hwi) (hp i).2.symm

private theorem finiteD_donald {F K : Type} [Fintype F] [DecidableEq F] [Fintype K]
    (X : K → Matrix F F ℂ) (w : K → ℝ≥0) (Y : Matrix F F ℂ)
    (hX : ∀ i, (X i).PosSemidef) (hY : Y.PosSemidef) (hw : ∑ i, w i = 1)
    (hM : (∑ i, (w i : ℝ) • X i).PosSemidef) :
    (∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) (∑ j, (w j : ℝ) • X j)) +
      finiteRelativeEntropy (∑ j, (w j : ℝ) • X j) Y ≤
      ∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) Y := by
  classical
  let M : Matrix F F ℂ := ∑ i, (w i : ℝ) • X i
  change (∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) M) + finiteRelativeEntropy M Y ≤ _
  by_cases hbad : ∃ i, w i ≠ 0 ∧ ¬ LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (X i).mulVecLin
  · obtain ⟨i, hi, hk⟩ := hbad
    have ht : (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) Y = ⊤ := by
      simp [finiteRelativeEntropy, hk, ENNReal.mul_top, hi]
    have hbound := Finset.single_le_sum (f := fun i => (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) Y)
      (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [ht] at hbound
    rw [top_le_iff.mp hbound]
    exact le_top
  push Not at hbad
  have hKY : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    change M *ᵥ v = 0
    simp only [M, Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · rw [show X i *ᵥ v = 0 from hbad i hi hv, smul_zero]
  have rew (Z : K → Matrix F F ℂ) (hk : ∀ i, w i ≠ 0 →
      LinearMap.ker (Z i).mulVecLin ≤ LinearMap.ker (X i).mulVecLin)
      (hZ : ∀ i, (Z i).PosSemidef) :
      ∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) (Z i) =
        ENNReal.ofReal (∑ i, (w i : ℝ) * trD (X i) (Z i)) := by
    have hnon i : 0 ≤ (w i : ℝ) * trD (X i) (Z i) := by
      by_cases hi : w i = 0
      · simp [hi]
      exact mul_nonneg (w i).2 (trD_nonneg (hX i) (hZ i) (hk i hi))
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnon i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · rw [ENNReal.ofReal_mul (p := (w i : ℝ)) (q := trD (X i) (Z i)) (w i).2]
      simp [ENNReal.ofReal_coe_nnreal, finiteRelativeEntropy, hk i hi, trD]
  have hnonM : 0 ≤ trD M Y := trD_nonneg hM hY hKY
  have hnonSum : 0 ≤ ∑ i, (w i : ℝ) * trD (X i) M := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    exact mul_nonneg (w i).2 (trD_nonneg (hX i) hM (finite_average_kernel hX hi))
  rw [rew (fun _ => M) (fun _ hi => finite_average_kernel hX hi) (fun _ => hM),
    show finiteRelativeEntropy M Y = ENNReal.ofReal (trD M Y) by simp [finiteRelativeEntropy, hKY, trD],
    rew (fun _ => Y) hbad (fun _ => hY), ← ENNReal.ofReal_add hnonSum hnonM]
  apply ENNReal.ofReal_le_ofReal
  have hwr : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw
  have trMul (Z : Matrix F F ℂ) : (M * Z).trace.re = ∑ i, (w i : ℝ) * (X i * Z).trace.re := by
    simp only [M, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have sumConst (a : ℝ) : (∑ i, (w i : ℝ) * a) = a := by rw [← Finset.sum_mul, hwr, one_mul]
  simp only [trD, fre_val, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← trMul, sumConst]
  ring_nf
  exact le_rfl

private theorem extendedD_donald {I K : Type} [Fintype K]
    (X : K → Matrix I I ℂ) (w : K → ℝ≥0) (Y : Matrix I I ℂ)
    (hX : ∀ i, RadiusPositiveArrays.PSDForms (X i)) (hY : RadiusPositiveArrays.PSDForms Y) (hw : ∑ i, w i = 1)
    (hM : RadiusPositiveArrays.PSDForms (∑ i, (w i : ℝ) • X i)) :
    (∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) (∑ j, (w j : ℝ) • X j)) +
      extendedRelativeEntropyNats (∑ j, (w j : ℝ) • X j) Y ≤
      ∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) Y := by
  let M : Matrix I I ℂ := ∑ i, (w i : ℝ) • X i
  change (∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) M) +
    extendedRelativeEntropyNats M Y ≤ _
  have hcont (Z : Matrix I I ℂ) (hZ : RadiusPositiveArrays.PSDForms Z) :
      Tendsto (fun s : Finset I => ∑ i, (w i : ℝ≥0∞) *
        finiteRelativeEntropy (compress s (X i)) (compress s Z)) atTop
        (𝓝 (∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) Z)) := by
    exact tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.const_mul (extendedD_tendsto _ _ (hX i) hZ)
      (Or.inr ENNReal.coe_ne_top)
  refine le_of_tendsto_of_tendsto' ((hcont M hM).add (extendedD_tendsto _ _ hM hY)) (hcont Y hY) fun s => ?_
  have hs : compress s M = ∑ j, (w j : ℝ) • compress s (X j) := by
    ext i j
    simp [M, compress, Matrix.sum_apply, Matrix.smul_apply]
  have hd := finiteD_donald (fun i => compress s (X i)) w (compress s Y)
    (fun i => compress_psd s (hX i)) (compress_psd s hY) hw (hs ▸ compress_psd s hM)
  simpa only [← hs] using hd

private theorem psdForms_weighted {I K : Type} [Fintype K] (X : K → Matrix I I ℂ)
    (w : K → ℝ≥0) (hX : ∀ k, RadiusPositiveArrays.PSDForms (X k)) :
    RadiusPositiveArrays.PSDForms (∑ k, (w k : ℝ) • X k) := by
  intro s z
  have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * (∑ k, (w k : ℝ) • X k) i j * z j) =
      ∑ k, (w k : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * X k i j * z j) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ i ∈ s, ∑ k, ∑ j ∈ s, star (z i) * (↑(w k : ℝ) * X k i j) * z j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i ∈ s, ∑ j ∈ s, star (z i) * (↑(w k : ℝ) * X k i j) * z j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

  rw [h, Complex.im_sum, Complex.re_sum]
  constructor
  · exact Finset.sum_eq_zero fun k _ => by
      change ((↑(w k : ℝ) : ℂ) * _).im = 0
      rw [Complex.im_ofReal_mul, (hX k s z).1, mul_zero]
  · exact Finset.sum_nonneg fun k _ => by
      change 0 ≤ ((↑(w k : ℝ) : ℂ) * _).re
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (w k).2 (hX k s z).2

private theorem density_weighted {I K : Type} [Countable I] [Fintype K]
    (rho : K → State I) (w : K → ℝ≥0) (hw : ∑ k, w k = 1) :
    IsDensity (∑ k, (w k : ℝ) • (rho k).coefficients) := by
  let M := ∑ k, (w k : ℝ) • (rho k).coefficients
  have hP : RadiusPositiveArrays.PSDForms M := psdForms_weighted _ w fun i => (rho i).density.2.1
  have hdiag : HasSum (fun i => (M i i).re) 1 := by
    have hterm (k : K) : HasSum (fun i => (w k : ℝ) * ((rho k).coefficients i i).re) (w k : ℝ) := by
      have h := (rho k).density.2.2.1.hasSum
      rw [(rho k).density.2.2.2] at h
      simpa using h.mul_left (w k : ℝ)
    convert hasSum_sum (s := Finset.univ) (fun k _ => hterm k) using 1
    · ext i
      simp [M, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum]
    · exact_mod_cast hw.symm
  exact ⟨(RadiusPositiveArrays.psd_tc hP hdiag.summable).1, hP, hdiag.summable, hdiag.tsum_eq⟩

private def Ensemble.average {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) : State I :=
  ⟨e.avg, density_weighted e.signal e.weight e.normalized⟩

private theorem Ensemble.donald {I : Type} [Countable I] {A : Set (State I)}
    (e : Ensemble A) (sigma : State I) :
    e.info + stateRelativeEntropyNats e.average sigma ≤
      ∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) sigma :=
  extendedD_donald (fun i => (e.signal i).coefficients) e.weight sigma.coefficients
    (fun i => (e.signal i).density.2.1) sigma.density.2.1 e.normalized e.average.density.2.1

private theorem Ensemble.info_le_capacity {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    e.info ≤ setChiCapacity A := by
  rw [capacity_eq_ensembles]
  exact le_iSup _ e

private theorem capacity_le_radius {I : Type} [Countable I] (A : Set (State I)) (sigma : State I) :
    setChiCapacity A ≤ radius A sigma := by
  rw [capacity_eq_ensembles]
  refine iSup_le fun e => ?_
  calc
    e.info ≤ e.info + stateRelativeEntropyNats e.average sigma := le_self_add
    _ ≤ ∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) sigma := e.donald sigma
    _ ≤ ∑ i, (e.weight i : ℝ≥0∞) * radius A sigma := Finset.sum_le_sum fun i _ =>
      mul_le_mul_right (le_iSup (fun rho : A => stateRelativeEntropyNats rho.val sigma) ⟨e.signal i, e.valid i⟩) _
    _ = radius A sigma := by rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, e.normalized]; simp

private theorem Ensemble.of_convexHull {I : Type} {A : Set (State I)} {M : Matrix I I ℂ}
    (hM : M ∈ convexHull ℝ (State.coefficients '' A)) : ∃ e : Ensemble A, e.avg = M := by
  obtain ⟨K, _, w, X, hw₀, hw₁, he, hM⟩ := mem_convexHull_iff_exists_fintype.mp hM
  choose rho hA hrho using he
  let E := Fintype.equivFin K
  let weight : Fin (Fintype.card K) → ℝ≥0 := fun i => ⟨w (E.symm i), hw₀ _⟩
  have hw : (∑ i, weight i) = 1 := by
    apply NNReal.coe_injective
    push_cast
    exact (E.symm.sum_comp w).trans hw₁
  refine ⟨⟨_, rho ∘ E.symm, weight, hw, fun i => hA _⟩, ?_⟩
  unfold Ensemble.avg
  change (∑ i, w (E.symm i) • (rho (E.symm i)).coefficients) = M
  simp_rw [hrho]
  exact (E.symm.sum_comp (fun k => w k • X k)).trans hM

private theorem stateRelativeEntropy_le_of_tendsto {I : Type} {rho sigma : ℕ → State I}
    {a b : State I} {bound : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : ∀ i j, Tendsto (fun n => (rho n).coefficients i j) atTop (𝓝 (a.coefficients i j)))
    (hb : ∀ i j, Tendsto (fun n => (sigma n).coefficients i j) atTop (𝓝 (b.coefficients i j)))
    (h : ∀ n, stateRelativeEntropyNats (rho n) (sigma n) ≤ bound n) (hlim : Tendsto bound atTop (𝓝 L)) :
    stateRelativeEntropyNats a b ≤ L := by
  have ht := extendedD_lsc (fun n => (rho n).density.2.1) (fun n => (sigma n).density.2.1)
    a.density.2.1 b.density.2.1 ha hb
  exact ht.trans ((liminf_le_liminf (Eventually.of_forall h)).trans_eq hlim.liminf_eq)

private theorem hull_radius_le {I : Type} [Countable I] (A : Set (State I)) (sigma : State I) (r : ℝ≥0∞)
    (h : ∀ rho ∈ A, stateRelativeEntropyNats rho sigma ≤ r) :
    ∀ rho ∈ stateClosedConvexHull A, stateRelativeEntropyNats rho sigma ≤ r := by
  intro rho hrho
  change rho.coefficients ∈ traceClosure (convexHull ℝ (State.coefficients '' A)) at hrho
  choose M hM htrace using fun n : ℕ => hrho (1 / ((n : ℝ) + 1)) (by positivity)
  choose e he using fun n => Ensemble.of_convexHull (hM n)
  have ht : ∀ i j, Tendsto (fun n => (e n).average.coefficients i j) atTop (𝓝 (rho.coefficients i j)) := by
    intro i j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    have hv : ENNReal.ofReal ‖(rho.coefficients - M n) i j‖ < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (entry_norm_le_traceSize _ _ _).trans_lt (htrace n)
    rw [← he n] at hv
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hv |>.le
  refine stateRelativeEntropy_le_of_tendsto ht (fun _ _ => tendsto_const_nhds) (bound := fun _ => r) (fun n => ?_) tendsto_const_nhds
  calc
    stateRelativeEntropyNats (e n).average sigma ≤ (e n).info + stateRelativeEntropyNats (e n).average sigma := le_add_self
    _ ≤ ∑ i, ((e n).weight i : ℝ≥0∞) * stateRelativeEntropyNats ((e n).signal i) sigma := (e n).donald sigma
    _ ≤ ∑ i, ((e n).weight i : ℝ≥0∞) * r :=
      Finset.sum_le_sum fun i _ => mul_le_mul_right (h _ ((e n).valid i)) _
    _ = r := by rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, (e n).normalized]; simp

private theorem approx_ensembles {I : Type} [Countable I] {A : Set (State I)} (hA : A.Nonempty) :
    ∃ e : ℕ → Ensemble A, Tendsto (fun n => (e n).info) atTop (𝓝 (setChiCapacity A)) := by
  obtain ⟨rho, hrho⟩ := hA
  let e₀ : Ensemble A := ⟨1, fun _ => rho, fun _ => 1, by simp, fun _ => hrho⟩
  have hL : IsLUB (Set.range fun e : Ensemble A => e.info) (setChiCapacity A) := by
    rw [capacity_eq_ensembles, iSup]
    exact isLUB_sSup _
  obtain ⟨u, _, _, hlim, hu⟩ := hL.exists_seq_monotone_tendsto ⟨e₀.info, e₀, rfl⟩
  choose e he using hu
  exact ⟨e, hlim.congr fun n => (he n).symm⟩

private theorem trace_diagonal_le_one {I : Type} (rho : State I) (i : I) :
    (rho.coefficients i i).re ≤ 1 := by
  rw [← rho.density.2.2.2]
  exact rho.density.2.2.1.le_tsum i (fun j _ => (RadiusPositiveArrays.psd_diag rho.density.2.1 j).2)

private theorem state_coeff_bound {I : Type} (rho : State I) (i j : I) :
    ‖rho.coefficients i j‖ ≤ 1 := by
  have h := RadiusPositiveArrays.psd_cs rho.density.2.1 i j
  have hprod := mul_le_mul (trace_diagonal_le_one rho i) (trace_diagonal_le_one rho j)
    (RadiusPositiveArrays.psd_diag rho.density.2.1 j).2 (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [norm_nonneg (rho.coefficients i j)]

private def Ensemble.mix {I : Type} {A : Set (State I)} (e f : Ensemble A)
    (a b : ℝ≥0) (hab : a + b = 1) : Ensemble A where
  n := e.n + f.n
  signal := Fin.append e.signal f.signal
  weight := Fin.append (fun i => a * e.weight i) (fun j => b * f.weight j)
  normalized := by
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum,
      e.normalized, f.normalized, mul_one, hab]
  valid i := by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simpa only [Fin.append_left] using e.valid j
    · simpa only [Fin.append_right] using f.valid j

private theorem Ensemble.mix_avg {I : Type} {A : Set (State I)} (e f : Ensemble A)
    (a b : ℝ≥0) (hab : a + b = 1) :
    (e.mix f a b hab).avg = (a : ℝ) • e.avg + (b : ℝ) • f.avg := by
  change (∑ i : Fin (e.n + f.n), ((Fin.append (fun i => a * e.weight i) (fun j => b * f.weight j) i : ℝ≥0) : ℝ) •
    (Fin.append e.signal f.signal i).coefficients) = (a : ℝ) • e.avg + (b : ℝ) • f.avg
  rw [Fin.sum_univ_add]
  simp only [Ensemble.avg, Fin.append_left, Fin.append_right, NNReal.coe_mul, mul_smul, Finset.smul_sum]

private theorem double_density {I : Type} [Countable I] (x y : State I)
    (a b : ℝ≥0) (hab : a + b = 1) : IsDensity ((a : ℝ) • x.coefficients + (b : ℝ) • y.coefficients) := by
  let rho : Fin 2 → State I := ![x, y]
  let w : Fin 2 → ℝ≥0 := ![a, b]
  have h := density_weighted rho w (by simpa [Fin.sum_univ_two, w] using hab)
  simpa [Fin.sum_univ_two, rho, w] using h

private theorem weighted_info_le_mix {I : Type} [Countable I] {A : Set (State I)} (e f : Ensemble A)
    (a b : ℝ≥0) (hab : a + b = 1) :
    (a : ℝ≥0∞) * (e.info + stateRelativeEntropyNats e.average (e.mix f a b hab).average) +
    (b : ℝ≥0∞) * (f.info + stateRelativeEntropyNats f.average (e.mix f a b hab).average) ≤ setChiCapacity A := by
  let m := (e.mix f a b hab).average
  refine (add_le_add (mul_le_mul_right (e.donald m) _) (mul_le_mul_right (f.donald m) _)).trans ?_
  change (a : ℝ≥0∞) * (∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) m) +
    (b : ℝ≥0∞) * (∑ j, (f.weight j : ℝ≥0∞) * stateRelativeEntropyNats (f.signal j) m) ≤ setChiCapacity A
  have heq : (e.mix f a b hab).info =
      (a : ℝ≥0∞) * (∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) m) +
      (b : ℝ≥0∞) * (∑ j, (f.weight j : ℝ≥0∞) * stateRelativeEntropyNats (f.signal j) m) := by
    change (∑ i : Fin (e.n + f.n),
      ((Fin.append (fun i => a * e.weight i) (fun j => b * f.weight j) i : ℝ≥0) : ℝ≥0∞) *
        stateRelativeEntropyNats (Fin.append e.signal f.signal i) m) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ENNReal.coe_mul, mul_assoc, Finset.mul_sum]
  rw [← heq]
  exact (e.mix f a b hab).info_le_capacity

private theorem info_half_le {I : Type} [Countable I] {A : Set (State I)}
    (e f : Ensemble A) (hfin : setChiCapacity A < ⊤) :
    stateRelativeEntropyNats e.average (e.mix f (1/2) (1/2) (by norm_num)).average ≤
      2 * setChiCapacity A - (e.info + f.info) := by
  have h := weighted_info_le_mix e f (1/2) (1/2) (by norm_num)
  let m := (e.mix f (1/2) (1/2) (by norm_num)).average
  have hh : ((1/2 : ℝ≥0) : ℝ≥0∞) * (e.info + stateRelativeEntropyNats e.average m) +
      ((1/2 : ℝ≥0) : ℝ≥0∞) * f.info ≤ setChiCapacity A := by
    exact (add_le_add le_rfl (mul_le_mul_right le_self_add _)).trans h
  rw [← mul_add] at hh
  have hh' := mul_le_mul_right hh (2 : ℝ≥0∞)
  rw [← mul_assoc, show (2 : ℝ≥0∞) * ((1/2 : ℝ≥0) : ℝ≥0∞) = 1 by exact_mod_cast (by norm_num : (2 : ℝ≥0) * (1/2 : ℝ≥0) = 1), one_mul] at hh'
  rw [add_right_comm] at hh'
  exact ENNReal.le_sub_of_add_le_left (ENNReal.add_ne_top.mpr
    ⟨(e.info_le_capacity.trans_lt hfin).ne, (f.info_le_capacity.trans_lt hfin).ne⟩) hh'

private theorem forms_of_entrywise_limit {I : Type} (u : ℕ → State I) (X : Matrix I I ℂ)
    (hconv : ∀ i j, Tendsto (fun n => (u n).coefficients i j) atTop (𝓝 (X i j))) :
    RadiusPositiveArrays.PSDForms X ∧ Summable (fun i => (X i i).re) ∧ (∑' i, (X i i).re) ≤ 1 := by
  have hP : RadiusPositiveArrays.PSDForms X := by
    intro s z
    have hterm (i j : I) : Tendsto (fun n => star (z i) * (u n).coefficients i j * z j) atTop
        (𝓝 (star (z i) * X i j * z j)) := ((hconv i j).const_mul _).mul_const _
    have ht := tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ => hterm i j
    have hclose : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
    exact hclose.mem_of_tendsto ht (Eventually.of_forall fun n => (u n).density.2.1 s z)
  have hs (s : Finset I) : Tendsto (fun n => ∑ i ∈ s, ((u n).coefficients i i).re) atTop
      (𝓝 (∑ i ∈ s, (X i i).re)) :=
    tendsto_finsetSum s fun i _ => (Complex.continuous_re.tendsto _).comp (hconv i i)
  have hn (i : I) := (RadiusPositiveArrays.psd_diag hP i).2
  have hsum u₀ (s : Finset I) : (∑ i ∈ s, ((u u₀).coefficients i i).re) ≤ 1 := by
    rw [← (u u₀).density.2.2.2]
    exact (u u₀).density.2.2.1.sum_le_tsum _ (fun i _ => (RadiusPositiveArrays.psd_diag (u u₀).density.2.1 i).2)
  have hle (s : Finset I) : (∑ i ∈ s, (X i i).re) ≤ 1 := le_of_tendsto' (hs s) (fun n => hsum n s)
  exact ⟨hP, summable_of_sum_le hn hle, Real.tsum_le_of_sum_le hn hle⟩

private theorem extendedD_trace_lower {I : Type} {X Y : Matrix I I ℂ}
    (hX : RadiusPositiveArrays.PSDForms X) (hY : RadiusPositiveArrays.PSDForms Y)
    (hXsum : Summable (fun i => (X i i).re)) (hYsum : Summable (fun i => (Y i i).re))
    (k : ℝ) (hk : 0 < k) :
    ENNReal.ofReal (Real.log k * (∑' i, (X i i).re) + (1 - k) * ∑' i, (Y i i).re) ≤
      extendedRelativeEntropyNats X Y := by
  have hXT : Tendsto (fun s : Finset I => ∑ i ∈ s, (X i i).re) atTop (𝓝 (∑' i, (X i i).re)) := hXsum.hasSum
  have hYT : Tendsto (fun s : Finset I => ∑ i ∈ s, (Y i i).re) atTop (𝓝 (∑' i, (Y i i).re)) := hYsum.hasSum
  refine le_of_tendsto' (ENNReal.tendsto_ofReal ((hXT.const_mul _).add (hYT.const_mul _))) fun s => ?_
  simp only [← trace_compress s]
  exact (finiteD_trace_lower (compress_psd s hX) (compress_psd s hY) k hk).trans (le_iSup (fun t =>
    finiteRelativeEntropy (compress t X) (compress t Y)) s)

private def Ensemble.single {I : Type} {A : Set (State I)} (rho : State I) (hrho : rho ∈ A) : Ensemble A :=
  ⟨1, fun _ => rho, fun _ => 1, by simp, fun _ => hrho⟩

private theorem Ensemble.single_avg {I : Type} {A : Set (State I)} (rho : State I) (hrho : rho ∈ A) :
    (Ensemble.single rho hrho).avg = rho.coefficients := by
  change (∑ _i : Fin 1, (1 : ℝ) • rho.coefficients) = rho.coefficients
  rw [Fin.sum_univ_one, one_smul]

private theorem lsc_limit_le {I : Type} {X Y : ℕ → Matrix I I ℂ} {A B : Matrix I I ℂ}
    (hX : ∀ n, RadiusPositiveArrays.PSDForms (X n)) (hY : ∀ n, RadiusPositiveArrays.PSDForms (Y n))
    (hA : RadiusPositiveArrays.PSDForms A) (hB : RadiusPositiveArrays.PSDForms B)
    (htX : ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (A i j)))
    (htY : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (B i j)))
    (bound : ℕ → ℝ≥0∞) (L : ℝ≥0∞) (h : ∀ n, extendedRelativeEntropyNats (X n) (Y n) ≤ bound n)
    (hlim : Tendsto bound atTop (𝓝 L)) : extendedRelativeEntropyNats A B ≤ L := by
  exact (extendedD_lsc hX hY hA hB htX htY).trans
    ((liminf_le_liminf (Eventually.of_forall h)).trans_eq hlim.liminf_eq)

private theorem positive_mixing {I : Type} {X Y : Matrix I I ℂ}
    (hX : RadiusPositiveArrays.PSDForms X) (hY : RadiusPositiveArrays.PSDForms Y) (a b : ℝ≥0) :
    RadiusPositiveArrays.PSDForms ((a : ℝ) • X + (b : ℝ) • Y) := by
  let mats : Fin 2 → Matrix I I ℂ := ![X, Y]
  let w : Fin 2 → ℝ≥0 := ![a, b]
  have hp (i : Fin 2) : RadiusPositiveArrays.PSDForms (mats i) := by fin_cases i <;> assumption
  simpa [Fin.sum_univ_two, mats, w] using psdForms_weighted mats w hp

private theorem mix_trace {I : Type} (X Y : Matrix I I ℂ)
    (hX : Summable (fun i => (X i i).re)) (hY : Summable (fun i => (Y i i).re)) (a b : ℝ≥0) :
    let M := (a : ℝ) • X + (b : ℝ) • Y
    Summable (fun i => (M i i).re) ∧
      (∑' i, (M i i).re) = (a : ℝ) * (∑' i, (X i i).re) + (b : ℝ) * (∑' i, (Y i i).re) := by
  dsimp only
  have he : (fun i => (((a : ℝ) • X + (b : ℝ) • Y) i i).re) =
      (fun i => (a : ℝ) * (X i i).re + (b : ℝ) * (Y i i).re) := by
    funext i
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  rw [he]
  exact ⟨(hX.mul_left _).add (hY.mul_left _),
    ((hX.hasSum.mul_left _).add (hY.hasSum.mul_left _)).tsum_eq⟩

private theorem mix_entry_tendsto {I : Type} {X : Matrix I I ℂ} {A : ℕ → Matrix I I ℂ} (Y : Matrix I I ℂ)
    (hA : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (X i j))) (a b : ℝ≥0) (i j : I) :
    Tendsto (fun n => (((a : ℝ) • Y + (b : ℝ) • A n) i j)) atTop (𝓝 (((a : ℝ) • Y + (b : ℝ) • X) i j)) := by
  simpa only [Matrix.add_apply, Matrix.smul_apply] using
    (tendsto_const_nhds (x := (a : ℝ) • Y i j)).add ((hA i j).const_smul (b : ℝ))

set_option maxHeartbeats 1200000 in
private theorem normalized_limit {I : Type} [Countable I] {A : Set (State I)}
    (hfin : setChiCapacity A < ⊤) (f : ℕ → Ensemble A) (X : Matrix I I ℂ)
    (hfinfo : Tendsto (fun n => (f n).info) atTop (𝓝 (setChiCapacity A)))
    (hf : ∀ i j, Tendsto (fun n => (f n).avg i j) atTop (𝓝 (X i j)))
    (hPX : RadiusPositiveArrays.PSDForms X) (hsumX : Summable (fun i => (X i i).re))
    (hmass : (∑' i, (X i i).re) ≤ 1) : (∑' i, (X i i).re) = 1 := by
  apply hmass.antisymm
  by_contra! hlt
  let mass := (1 + ∑' i, (X i i).re) / 2
  have hm : mass < 1 := by dsimp [mass]; linarith
  obtain ⟨r, hr, hpos⟩ : ∃ r : ℝ, 0 < r ∧ 0 < Real.log r + (1 - r) * mass := by
    let r : ℝ := 1 + (1 - mass)
    have hr : 1 < r := by dsimp [r]; linarith
    have ht := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans hr)
    have hpos : 0 < 1 - r⁻¹ + (1 - r) * mass := by
      have hs : 0 < (1 - mass)^2 := sq_pos_of_pos (sub_pos.mpr hm)
      have hmul : 0 < r * (1 - r⁻¹ + (1 - r) * mass) := by
        rw [mul_add, mul_sub, mul_inv_cancel₀ (zero_lt_one.trans hr).ne', mul_one]
        dsimp [r] at *
        nlinarith [mul_pos (sub_pos.mpr hm) hs]
      exact pos_of_mul_pos_right hmul (zero_lt_one.trans hr).le
    exact ⟨r, zero_lt_one.trans hr, by linarith⟩
  let d := ENNReal.ofReal (Real.log r + (1 - r) * mass)
  have hd : 0 < d := ENNReal.ofReal_pos.mpr hpos
  have hlower (n : ℕ) : d ≤ 2 * setChiCapacity A - ((f n).info + setChiCapacity A) := by
    let Y : Matrix I I ℂ := (f n).avg
    let M : Matrix I I ℂ := ((1/2 : ℝ≥0) : ℝ) • Y + ((1/2 : ℝ≥0) : ℝ) • X
    have hPY : RadiusPositiveArrays.PSDForms Y := (f n).average.density.2.1
    have hPM : RadiusPositiveArrays.PSDForms M := positive_mixing hPY hPX _ _
    obtain ⟨hMs, hMt⟩ := mix_trace Y X (f n).average.density.2.2.1 hsumX (1/2) (1/2)
    have hMt' : (∑' i, (M i i).re) = mass := by
      rw [hMt, show (∑' i, (Y i i).re) = 1 from (f n).average.density.2.2.2]
      dsimp [mass]
      ring
    have htrace := extendedD_trace_lower hPY hPM (f n).average.density.2.2.1 hMs r hr
    rw [show (∑' i, (Y i i).re) = 1 from (f n).average.density.2.2.2, hMt', mul_one] at htrace
    refine htrace.trans (lsc_limit_le (fun _ => hPY)
      (fun m => ((f n).mix (f m) (1/2) (1/2) (by norm_num)).average.density.2.1)
      hPY hPM (fun _ _ => tendsto_const_nhds) ?_ _ _ (fun m => info_half_le (f n) (f m) hfin) ?_)
    · intro i j
      simpa only [Ensemble.average, Ensemble.mix_avg] using mix_entry_tendsto Y hf (1/2) (1/2) i j
    · exact ENNReal.Tendsto.sub tendsto_const_nhds ((tendsto_const_nhds (x := (f n).info)).add hfinfo)
        (Or.inl (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hfin.ne))
  have htl : Tendsto (fun n => 2 * setChiCapacity A - ((f n).info + setChiCapacity A)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 2 * setChiCapacity A))
      (hfinfo.add (tendsto_const_nhds (x := setChiCapacity A))) (Or.inl (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hfin.ne))
    simpa [two_mul] using h
  exact (not_le_of_gt hd) (ge_of_tendsto' htl hlower)

set_option maxHeartbeats 1200000 in
private theorem center_of_optimal_limit {I : Type} [Countable I] {A : Set (State I)}
    (hfin : setChiCapacity A < ⊤) (f : ℕ → Ensemble A) (omega : State I)
    (hfinfo : Tendsto (fun n => (f n).info) atTop (𝓝 (setChiCapacity A)))
    (hf : ∀ i j, Tendsto (fun n => (f n).avg i j) atTop (𝓝 (omega.coefficients i j))) :
    RadiusCenter A omega := by
  let X := omega.coefficients
  intro rho hrho
  let single := Ensemble.single rho hrho
  let b (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hb (n : ℕ) : b n ≠ 0 := by dsimp [b]; positivity
  let a (n : ℕ) : ℝ≥0 := 1 - b n
  have hb_le (n : ℕ) : b n ≤ 1 := by
    dsimp [b]
    exact div_le_one_of_le₀ (by simp) (by positivity)
  have hnorm (n : ℕ) : a n + b n = 1 := tsub_add_cancel_of_le (hb_le n)
  let mid (n : ℕ) : State I := ⟨(b n : ℝ) • rho.coefficients + (a n : ℝ) • (X : Matrix I I ℂ),
    double_density rho omega (b n) (a n) (by rw [add_comm]; exact hnorm n)⟩
  have hc (n : ℕ) : stateRelativeEntropyNats rho (mid n) ≤ setChiCapacity A := by
    let q := (b n : ℝ≥0∞)
    let p := (a n : ℝ≥0∞)
    have hq0 : q ≠ 0 := by simpa [q] using hb n
    have hqtop : q ≠ ⊤ := ENNReal.coe_ne_top
    let g (m : ℕ) := (single.mix (f m) (b n) (a n) (by rw [add_comm]; exact hnorm n)).average
    have hpq : p + q = 1 := by
      change ((a n : ℝ≥0∞) + (b n : ℝ≥0∞)) = 1
      exact_mod_cast hnorm n
    have hell (m : ℕ) : q * stateRelativeEntropyNats rho (g m) + p * (f m).info ≤ setChiCapacity A := by
      have hw := weighted_info_le_mix single (f m) (b n) (a n) (by rw [add_comm]; exact hnorm n)
      have hs : single.average = rho := by
        have he : single.average.coefficients = rho.coefficients := Ensemble.single_avg _ _
        exact state_ext he
      rw [hs] at hw
      refine le_trans ?_ hw
      exact add_le_add (mul_le_mul_right le_add_self _) (mul_le_mul_right le_self_add _)
    have hlim : stateRelativeEntropyNats rho (mid n) ≤
        q⁻¹ * (setChiCapacity A - p * setChiCapacity A) := by
      refine stateRelativeEntropy_le_of_tendsto (rho := fun _ => rho) (sigma := g)
        (bound := fun m => q⁻¹ * (setChiCapacity A - p * (f m).info))
        (fun _ _ => tendsto_const_nhds) ?_ (fun m => ?_) ?_
      · intro i j
        have hs : single.avg = rho.coefficients := Ensemble.single_avg rho hrho
        simpa only [g, Ensemble.average, Ensemble.mix_avg, hs, mid, X] using
          mix_entry_tendsto rho.coefficients hf (b n) (a n) i j
      · have hpm : p * (f m).info ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ((f m).info_le_capacity.trans_lt hfin).ne
        have hle : q * stateRelativeEntropyNats rho (g m) ≤ setChiCapacity A - p * (f m).info :=
          ENNReal.le_sub_of_add_le_left hpm (by simpa only [add_comm] using hell m)
        have hscaled := mul_le_mul_right hle q⁻¹
        rw [ENNReal.inv_mul_cancel_left hq0 hqtop] at hscaled
        exact hscaled
      · refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inl hfin.ne))
          (Or.inr (ENNReal.inv_ne_top.mpr (by simpa [q] using hb n)))
        exact ENNReal.Tendsto.const_mul hfinfo (Or.inr ENNReal.coe_ne_top)
    have hscaled : p * setChiCapacity A + q * setChiCapacity A = setChiCapacity A := by
      rw [← add_mul, hpq, one_mul]
    have hcancel : setChiCapacity A - p * setChiCapacity A = q * setChiCapacity A := by
      calc
        _ = (p * setChiCapacity A + q * setChiCapacity A) - p * setChiCapacity A :=
          congrArg (fun t => t - p * setChiCapacity A) hscaled.symm
        _ = _ := ENNReal.add_sub_cancel_left (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne)
    rw [hcancel, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa [q] using hb n) ENNReal.coe_ne_top, one_mul] at hlim
    exact hlim
  refine stateRelativeEntropy_le_of_tendsto (rho := fun _ => rho) (sigma := mid)
    (fun _ _ => tendsto_const_nhds) ?_ hc tendsto_const_nhds
  intro i j
  have hbn : Tendsto (fun n => (b n : ℝ)) atTop (𝓝 0) := by
    simpa only [b, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      tendsto_one_div_add_atTop_nhds_zero_nat
  have han : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => (1 : ℝ) - (b n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbn
    refine ht.congr (fun n => ?_)
    simp only [a, NNReal.coe_sub (hb_le n), NNReal.coe_one]
  simpa only [mid, Matrix.add_apply, Matrix.smul_apply, one_smul, zero_smul, zero_add] using
    (hbn.smul_const (rho.coefficients i j)).add (han.smul_const (X i j))

set_option maxHeartbeats 1800000 in
private theorem center_exists {I : Type} [Countable I] (A : Set (State I)) (hA : A.Nonempty)
    (hfin : setChiCapacity A < ⊤) : ∃ omega : State I, omega ∈ stateClosedConvexHull A ∧ RadiusCenter A omega := by
  obtain ⟨e, hinfo⟩ := approx_ensembles hA
  let K : Set (I → I → ℂ) := {X | ∀ i j, X i j ∈ Metric.closedBall 0 1}
  have hK : IsCompact K := by
    change IsCompact {X : I → I → ℂ | ∀ i, X i ∈ {x : I → ℂ | ∀ j, x j ∈ Metric.closedBall 0 1}}
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hmem (n : ℕ) : (e n).avg ∈ K := by
    change ∀ i j, (e n).avg i j ∈ Metric.closedBall (0 : ℂ) 1
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact fun i j => state_coeff_bound (e n).average i j
  obtain ⟨X, _, k, hk, hX⟩ := hK.tendsto_subseq hmem
  let f (n : ℕ) := e (k n)
  have hfinfo : Tendsto (fun n => (f n).info) atTop (𝓝 (setChiCapacity A)) := hinfo.comp hk.tendsto_atTop
  have hf (i j : I) : Tendsto (fun n => (f n).avg i j) atTop (𝓝 (X i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hX i) j
  obtain ⟨hPX, hsumX, hmass⟩ := forms_of_entrywise_limit (fun n => (f n).average) X hf
  have hfull := normalized_limit hfin f _ hfinfo hf hPX hsumX hmass
  let omega : State I := ⟨X, (RadiusPositiveArrays.psd_tc hPX hsumX).1, hPX, hsumX, hfull⟩
  refine ⟨omega, ?_, ?_⟩
  · have h := BosonicLearn.density_tendsto_of_entrywise (fun n => (f n).avg) (X : Matrix I I ℂ)
      (fun n => (f n).average.density) omega.density hf
    intro eps heps
    obtain ⟨n, hn⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.mpr heps)).exists
    have hh : traceSize (omega.coefficients - (f n).avg) < ENNReal.ofReal eps := by
      rw [traceSize_sub_comm]
      exact hn
    exact ⟨(f n).avg, (f n).mem_convexHull, hh⟩
  · exact center_of_optimal_limit hfin f omega hfinfo hf

private theorem klein_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : b = 0 → a = 0)
    (hne : a ≠ b) : 0 < a * Real.log a - a * Real.log b + b - a := by
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hne ((h0 h.symm).trans h))
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa using hb'
  have hd : b / a ≠ 1 := by
    rw [ne_eq, div_eq_iff ha.ne', one_mul]
    exact hne.symm
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb' ha) hd
  rw [Real.log_div hb'.ne' ha.ne'] at hh
  have ht := mul_lt_mul_of_pos_left hh ha
  rw [mul_sub a (b / a) 1, mul_comm a (b / a), div_mul_cancel₀ _ ha.ne', mul_one] at ht
  linarith

private theorem finiteD_eq_zero_imp {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hzero : finiteRelativeEntropy X Y = 0) : X = Y := by
  have hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    by_contra h
    simp [finiteRelativeEntropy, h] at hzero
  have hD : trD X Y = 0 := by
    exact le_antisymm (ENNReal.ofReal_le_ofReal_iff (p := trD X Y) (q := 0) le_rfl |>.mp (by
      simpa [finiteRelativeEntropy, hK, trD] using hzero.le)) (trD_nonneg hX hY hK)
  let U : Matrix F F ℂ := hX.isHermitian.eigenvectorUnitary
  let V : Matrix F F ℂ := hY.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let C := star U * V
  let w (i j : F) := Complex.normSq (C i j)
  have hU : U ∈ unitary (Matrix F F ℂ) := hX.isHermitian.eigenvectorUnitary.2
  have hV : V ∈ unitary (Matrix F F ℂ) := hY.isHermitian.eigenvectorUnitary.2
  have hC : C ∈ unitary (Matrix F F ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have eqX : X = U * diagonal (RCLike.ofReal ∘ x) * star U := hX.isHermitian.spectral_theorem
  have eqY : Y = V * diagonal (RCLike.ofReal ∘ y) * star V := hY.isHermitian.spectral_theorem
  have hrow i : ∑ j, w i j = 1 := radius_row_normSq hC i
  have hcol j : ∑ i, w i j = 1 := radius_col_normSq hC j
  have rotate : W X Y hY.isHermitian = star C * diagonal (RCLike.ofReal ∘ x) * C := by
    unfold W
    change star V * X * V = _
    calc
      star V * X * V = star V * (U * diagonal (RCLike.ofReal ∘ x) * star U) * V := by rw [← eqX]
      _ = _ := by simp only [C, star_mul, star_star, mul_assoc]
  have hdiag j : (W X Y hY.isHermitian j j).re = ∑ i, x i * w i j := by
    rw [rotate, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change ((starRingEnd ℂ (C i j) * (x i : ℂ)) * C i j).re = _
    rw [mul_comm _ (x i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hek i j (h : w i j ≠ 0) (hj : y j = 0) : x i = 0 := by
    have hz := (ker_iff X Y hX hY.isHermitian).mp hK j hj
    have hd := hdiag j
    rw [hz, Complex.zero_re] at hd
    have hn k : 0 ≤ x k * w k j := mul_nonneg (hX.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
    have ht := Finset.single_le_sum (f := fun k => x k * w k j) (fun k _ => hn k) (Finset.mem_univ i)
    rw [← hd] at ht
    exact (mul_eq_zero.mp (ht.antisymm (hn i))).resolve_right h
  have trX : X.trace.re = ∑ i, x i := by
    simpa [Complex.re_sum, x, Function.comp_def] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have trY : Y.trace.re = ∑ j, y j := by
    simpa [Complex.re_sum, y, Function.comp_def] using congrArg Complex.re hY.isHermitian.trace_eq_sum_eigenvalues
  have hlogX : (X * cfc Real.log X).trace.re = ∑ i, x i * Real.log (x i) := by
    rw [RadiusFiniteContinuity.re_tr_mul_cfc X X hX.isHermitian, W, RadiusFiniteContinuity.Ustar_B_U X hX.isHermitian]
    simp [x, Function.comp_def]
  let term (i j : F) := (x i * Real.log (x i) - x i * Real.log (y j) + y j - x i) * w i j
  have hterm (i j : F) : 0 ≤ term i j := by
    by_cases hw : w i j = 0
    · simp [term, hw]
    exact mul_nonneg (klein_sc _ _ (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j) (hek i j hw))
      (Complex.normSq_nonneg _)
  have row (g : F → ℝ) : (∑ j, ∑ i, g i * w i j) = ∑ i, g i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
  have col (g : F → ℝ) : (∑ j, ∑ i, g j * w i j) = ∑ j, g j := by
    simp_rw [← Finset.mul_sum, hcol, mul_one]
  have hsum : (∑ j, ∑ i, term i j) = 0 := by
    rw [← hD, trD, fre_val, hlogX, RadiusFiniteContinuity.re_tr_mul_cfc X Y hY.isHermitian, trX, trY]
    simp only [term, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [row, col, row]
    simp_rw [hdiag, Finset.sum_mul]
    simpa only [mul_right_comm, y]
  have hxy (i j : F) : x i = y j ∨ C i j = 0 := by
    by_cases hw : w i j = 0
    · exact Or.inr (Complex.normSq_eq_zero.mp hw)
    by_contra! h
    have hp := mul_pos (klein_strict (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j) (hek i j hw) h.1)
      ((Complex.normSq_nonneg _).lt_of_ne (Ne.symm hw))
    have hs₁ := Finset.single_le_sum (f := fun i => term i j) (fun i _ => hterm i j) (Finset.mem_univ i)
    have hs₂ := Finset.single_le_sum (f := fun j => ∑ i, term i j)
      (fun j _ => Finset.sum_nonneg fun i _ => hterm i j) (Finset.mem_univ j)
    exact (lt_irrefl (0 : ℝ)) ((hp.trans_le (hs₁.trans hs₂)).trans_eq hsum)
  have hcomm : diagonal (RCLike.ofReal ∘ x) * C = C * diagonal (RCLike.ofReal ∘ y) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases hxy i j with he | h0
    · simp [Function.comp_def, he, mul_comm]
    · simp [h0]
  have hUV : U * C = V := by
    rw [show C = star U * V from rfl, ← mul_assoc, (Unitary.mem_iff.mp hU).2, one_mul]
  have hVU : C * star V = star U := by
    rw [show C = star U * V from rfl, mul_assoc, (Unitary.mem_iff.mp hV).2, mul_one]
  calc
    X = U * diagonal (RCLike.ofReal ∘ x) * (C * star V) := by rw [hVU]; exact eqX
    _ = U * (diagonal (RCLike.ofReal ∘ x) * C) * star V := by simp only [mul_assoc]
    _ = Y := by rw [hcomm, ← mul_assoc U, hUV]; exact eqY.symm

private theorem center_unique {I : Type} [Countable I] (A : Set (State I)) (hA : A.Nonempty)
    (hfin : setChiCapacity A < ⊤) (omega : State I) (hmem : omega ∈ stateClosedConvexHull A)
    (hcen : RadiusCenter A omega) : ∀ sigma, RadiusCenter A sigma → sigma = omega := by
  intro sigma hsig
  let B := A ∪ {omega}
  have hB : B.Nonempty := hA.mono Set.subset_union_left
  have hb (rho : State I) (hrho : rho ∈ B) : stateRelativeEntropyNats rho sigma ≤ setChiCapacity A := by
    rcases hrho with he | he
    · exact hsig rho he
    · have : rho = omega := he
      subst rho
      exact hull_radius_le A sigma _ hsig omega hmem
  have hcap : setChiCapacity B = setChiCapacity A := by
    refine le_antisymm ((capacity_le_radius B sigma).trans (iSup_le fun x : B => hb x.val x.property)) ?_
    exact iSup_le fun mu => le_iSup (fun mu : {mu : ProbabilityMeasure (State I) // FiniteEnsembleOn mu B} =>
      measureHolevo (mu.val : Measure (State I))) ⟨mu.val, mu.property.1, mu.property.2.trans Set.subset_union_left⟩
  have hωB : RadiusCenter B omega := by
    intro rho hrho
    rw [hcap]
    rcases hrho with he | he
    · exact hcen rho he
    · have : rho = omega := he
      subst rho
      simp only [stateRelativeEntropyNats, extendedRelativeEntropyNats, finiteD_self, iSup_const, bot_eq_zero']
      exact bot_le
  obtain ⟨e, ht⟩ := approx_ensembles hB
  let C := setChiCapacity B
  have hfB : setChiCapacity B < ⊤ := hcap.symm ▸ hfin
  let d (n : ℕ) := C - (e n).info
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, C] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := C)) ht (Or.inl hfB.ne)
  have hD {s : State I} (hs : RadiusCenter B s) (n : ℕ) :
      stateRelativeEntropyNats (e n).average s ≤ d n := by
    apply ENNReal.le_sub_of_add_le_left ((e n).info_le_capacity.trans_lt hfB).ne
    calc
      _ ≤ ∑ i, ((e n).weight i : ℝ≥0∞) * stateRelativeEntropyNats ((e n).signal i) s := (e n).donald s
      _ ≤ ∑ i, ((e n).weight i : ℝ≥0∞) * C := Finset.sum_le_sum fun i _ => mul_le_mul_right (hs _ ((e n).valid i)) _
      _ = C := by rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, (e n).normalized]; simp
  let K : Set (I → I → ℂ) := {X | ∀ i j, X i j ∈ Metric.closedBall 0 1}
  have hK : IsCompact K := by
    change IsCompact {X : I → I → ℂ | ∀ i, X i ∈ {x : I → ℂ | ∀ j, x j ∈ Metric.closedBall 0 1}}
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hmem' (n : ℕ) : (e n).avg ∈ K := by
    change ∀ i j, (e n).avg i j ∈ Metric.closedBall (0 : ℂ) 1
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact fun i j => state_coeff_bound (e n).average i j
  obtain ⟨X, _, k, hk, hX⟩ := hK.tendsto_subseq hmem'
  have hX' (i j : I) : Tendsto (fun n => (e (k n)).avg i j) atTop (𝓝 (X i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hX i) j
  obtain ⟨hPX, _, _⟩ := forms_of_entrywise_limit (fun n => (e (k n)).average) X hX'
  have hD' (s : State I) (hs : RadiusCenter B s) : extendedRelativeEntropyNats X s.coefficients = 0 := by
    apply nonpos_iff_eq_zero.mp
    exact lsc_limit_le (fun n => (e (k n)).average.density.2.1) (fun _ => s.density.2.1)
      hPX s.density.2.1 hX' (fun _ _ => tendsto_const_nhds) (d ∘ k) 0
      (fun n => hD hs (k n)) (hd.comp hk.tendsto_atTop)
  have eq (s : State I) (hs : RadiusCenter B s) : X = s.coefficients := by
    ext i j
    let r : Finset I := {i, j}
    have hz : finiteRelativeEntropy (compress r X) (compress r s.coefficients) = 0 := by
      apply nonpos_iff_eq_zero.mp
      rw [← hD' s hs]
      exact le_iSup (fun t : Finset I => finiteRelativeEntropy (compress t X) (compress t s.coefficients)) r
    exact congrFun (congrFun (finiteD_eq_zero_imp (compress_psd r hPX) (compress_psd r s.density.2.1) hz)
      (⟨i, by simp [r]⟩ : r)) (⟨j, by simp [r]⟩ : r)
  exact state_ext ((eq sigma (fun x hx => hcap.symm ▸ hb x hx)).symm.trans (eq omega hωB))

private theorem unique_radius_center {I : Type} [Countable I] (A : Set (State I)) (hA : A.Nonempty)
    (hfin : setChiCapacity A < ⊤) : ∃! omega : State I, RadiusCenter A omega := by
  obtain ⟨omega, hmem, hcen⟩ := center_exists A hA hfin
  exact ⟨omega, hcen, center_unique A hA hfin omega hmem hcen⟩

private theorem action_entropy_le {I : Type} [Countable I] [Nonempty I]
    (P : StateChannel I I) (rho sigma : State I) :
    stateRelativeEntropyNats (P.action rho) (P.action sigma) ≤ stateRelativeEntropyNats rho sigma := by
  unfold stateRelativeEntropyNats
  rw [P.action_eq, P.action_eq]
  exact QAlgorithms.Papers.Independent.Gap48.P45.extendedRelativeEntropy_monotone_of_finite_ssa
    SimpleSSA.Monotone.eq_4 ⟨P.map, P.channel⟩ _ _ rho.density sigma.density

private theorem center_mem_isInvariant {I : Type} [Countable I] [Nonempty I]
    (A : Set (State I)) (hA : A.Nonempty) (hfin : setChiCapacity A < ⊤)
    (unique : ∀ (B : Set (State I)), B.Nonempty → setChiCapacity B < ⊤ →
      ∃! omega : State I, RadiusCenter B omega)
    (hull : ∀ (B : Set (State I)) (omega : State I) (c : ℝ≥0∞),
      (∀ rho ∈ B, stateRelativeEntropyNats rho omega ≤ c) →
      ∀ rho ∈ stateClosedConvexHull B, stateRelativeEntropyNats rho omega ≤ c)
    (omega : State I) (hCenter : RadiusCenter A omega) :
    CommonChannelInvariant (PreservingChannels A) omega := by
  intro P hP
  let B := P.action '' A
  have hform : B ⊆ stateClosedConvexHull A ∧ setChiCapacity B = setChiCapacity A := hP
  have hB : B.Nonempty := hA.image _
  obtain ⟨z, _, hz⟩ := unique B hB (hform.2 ▸ hfin)
  have h1 : RadiusCenter B omega := by
    intro x hx
    rw [hform.2]
    exact hull A omega _ hCenter x (hform.1 hx)
  have h2 : RadiusCenter B (P.action omega) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hform.2]
    exact (action_entropy_le P x omega).trans (hCenter x hx)
  exact (hz _ h2).trans (hz _ h1).symm

private theorem restricted_radius_of_center {I : Type} (A : Set (State I)) (hA : A.Nonempty)
    (F : Set (StateChannel I I)) (hlower : ∀ sigma : State I, setChiCapacity A ≤ radius A sigma)
    (hcenter : setChiCapacity A < ⊤ →
      CommonChannelInvariant F (optimalAverage A hA) ∧ optimalAverage A hA ∈ stateClosedConvexHull A ∧
      RadiusCenter A (optimalAverage A hA)) :
    setChiCapacity A = (⨅ sigma : {s : State I // CommonChannelInvariant F s ∧ s ∈ stateClosedConvexHull A},
      radius A sigma.val) ∧
    ({s : State I | CommonChannelInvariant F s ∧ s ∈ stateClosedConvexHull A} = ∅ → setChiCapacity A = ⊤) ∧
    (∀ sigma : State I, sigma ∈ stateClosedConvexHull A → CommonChannelInvariant F sigma →
      (∀ tau ∈ stateClosedConvexHull A, CommonChannelInvariant F tau → tau = sigma) →
      setChiCapacity A = radius A sigma ∧
        (setChiCapacity A < ⊤ → optimalAverage A hA = sigma)) := by
  classical
  let Inv := {s : State I // CommonChannelInvariant F s ∧ s ∈ stateClosedConvexHull A}
  have heq : setChiCapacity A = ⨅ sigma : Inv, radius A sigma.val := by
    refine le_antisymm (le_iInf fun sigma => hlower sigma.val) ?_
    by_cases hfinite : setChiCapacity A < ⊤
    · obtain ⟨hinv, hmem, hb⟩ := hcenter hfinite
      exact (iInf_le (fun sigma : Inv => radius A sigma.val) ⟨_, hinv, hmem⟩).trans
        (iSup_le fun rho : A => hb rho.val rho.property)
    · rw [top_le_iff.mp (not_lt.mp hfinite)]
      exact le_top
  refine ⟨heq, ?_, ?_⟩
  · intro h
    have : IsEmpty Inv := ⟨fun sigma => (h ▸ sigma.property : sigma.val ∈ (∅ : Set (State I))).elim⟩
    rw [heq, iInf_of_empty]
  · intro sigma hmem hinv huniq
    have huniq' (tau : Inv) : tau.val = sigma := huniq tau.val tau.property.2 tau.property.1
    have hrad : (⨅ tau : Inv, radius A tau.val) = radius A sigma := by
      refine le_antisymm (iInf_le (fun tau : Inv => radius A tau.val) ⟨sigma, hinv, hmem⟩) ?_
      exact le_iInf fun tau => (congrArg (radius A) (huniq' tau)).ge
    refine ⟨heq.trans hrad, fun hf => ?_⟩
    obtain ⟨hi, hm, _⟩ := hcenter hf
    exact huniq (optimalAverage A hA) hm hi

end InvariantRadius

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Gap48.P18
open scoped ENNReal
open InvariantRadius

/-- Corollary 9 of Shirokov, arXiv:quant-ph/0510073v2. -/
theorem solution {I : Type} [Countable I] [Nonempty I]
    (A : Set (State I)) (hA : A.Nonempty) (F : Set (StateChannel I I))
    (hF : F ⊆ PreservingChannels A) :
    setChiCapacity A = (⨅ sigma : {s : State I // CommonChannelInvariant F s ∧ s ∈ stateClosedConvexHull A},
      radius A sigma.val) ∧
    ({s : State I | CommonChannelInvariant F s ∧ s ∈ stateClosedConvexHull A} = ∅ → setChiCapacity A = ⊤) ∧
    (∀ sigma : State I, sigma ∈ stateClosedConvexHull A → CommonChannelInvariant F sigma →
      (∀ tau ∈ stateClosedConvexHull A, CommonChannelInvariant F tau → tau = sigma) →
      setChiCapacity A = radius A sigma ∧
        (setChiCapacity A < ⊤ → optimalAverage A hA = sigma)) := by
  apply restricted_radius_of_center A hA F (capacity_le_radius A)
  intro hfin
  obtain ⟨omega, hmem, hcen⟩ := center_exists A hA hfin
  have hExists : ∃ z, RadiusCenter A z := ⟨omega, hcen⟩
  have hchoice : RadiusCenter A (optimalAverage A hA) := by
    unfold optimalAverage
    rw [dif_pos hExists]
    exact Classical.choose_spec hExists
  have heq : optimalAverage A hA = omega := center_unique A hA hfin omega hmem hcen _ hchoice
  rw [heq]
  have hInv := center_mem_isInvariant A hA hfin unique_radius_center hull_radius_le omega hcen
  exact ⟨fun P hP => hInv P (hF hP), hmem, hcen⟩
