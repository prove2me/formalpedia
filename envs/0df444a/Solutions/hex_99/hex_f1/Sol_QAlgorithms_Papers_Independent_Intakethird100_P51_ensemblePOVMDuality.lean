-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.ensemblePOVMDuality
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:18:23.070138+00:00
-- url     : https://prove2.me/submissions/d7a73138-bf85-4920-8a98-a441bd0e2081

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma rootHerm (X : Mat I) : (cfc Real.sqrt X).IsHermitian :=
  cfc_predicate _ _

private lemma rootSq {X : Mat I} (h : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  rw [h.1.cfc_eq]
  conv => rhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
private lemma invHerm (X : Mat I) : (inverseRoot X).IsHermitian :=
  cfc_predicate _ _

private lemma invSq {X : Mat I} (h : X.PosDef) :
    inverseRoot X * cfc Real.sqrt X = 1 := by
  unfold inverseRoot
  rw [h.1.cfc_eq, h.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  have e : (fun i => (((Real.sqrt (h.1.eigenvalues i))⁻¹ : ℝ) : ℂ) *
      (Real.sqrt (h.1.eigenvalues i) : ℂ)) = fun _ => (1 : ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (h.eigenvalues_pos i)).ne',
      Complex.ofReal_one]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  rw [e, diagonal_one, map_one]

private lemma dualProb {O : Type} {X : Mat I} (h : X.PosSemidef) (E : O → Mat I) (b : O) :
    effectProb (E b) X = (dualUnnormalized X E b).trace.re := by
  unfold effectProb dualUnnormalized
  rw [trace_mul_cycle, rootSq h, trace_mul_comm]
theorem solution {A J O : Type}
    [Fintype A] [Fintype J] [Fintype O]
    [DecidableEq A] [DecidableEq J] [DecidableEq O]
    [Nonempty A] [Nonempty J] [Nonempty O] (rho : Mat A) (hr : FaithfulDensity rho) :
    (∀ w : J → ℝ, (∀ j, 0 < w j) → (∑ j, w j) = 1 →
      ∀ sigma : J → Mat A, (∀ j, IsDensityMatrix (sigma j)) → average w sigma = rho →
        IsPOVM (dualEffects rho w sigma) ∧
        (∀ j, effectProb (dualEffects rho w sigma j) rho = w j) ∧
        (∀ j, dualStates rho (dualEffects rho w sigma) j = sigma j)) ∧
    (∀ E : O → Mat A, IsPOVM E → (∀ b, E b ≠ 0) →
      (∀ b, 0 < effectProb (E b) rho) ∧
      IsLaw (fun b => effectProb (E b) rho) ∧
      (∀ b, IsDensityMatrix (dualStates rho E b)) ∧
      average (fun b => effectProb (E b) rho) (dualStates rho E) = rho ∧
      dualEffects rho (fun b => effectProb (E b) rho) (dualStates rho E) = E) := by
  let S := cfc Real.sqrt rho
  let T := inverseRoot rho
  have l : T * S = 1 := invSq hr.1
  have r : S * T = 1 := by
    have u := congrArg conjTranspose l
    simpa only [conjTranspose_mul, (rootHerm _).eq, (invHerm _).eq, conjTranspose_one, S, T] using u
  have sq : S * S = rho := rootSq hr.1.posSemidef
  have cancel (Z : Mat A) : T * (S * Z * S) * T = Z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul, Matrix.mul_assoc, r, Matrix.mul_one]
  constructor
  · intro w hw hw' sigma hs ha
    let E := dualEffects rho w sigma
    have dual (j) : dualUnnormalized rho E j = (w j : ℂ) • sigma j := by
      change S * ((w j : ℂ) • (T * sigma j * T)) * S = _
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, r,
        Matrix.one_mul, Matrix.mul_assoc, l, Matrix.mul_one]
    have prob (j) : effectProb (E j) rho = w j := by
      rw [dualProb hr.1.posSemidef E, dual, trace_smul, (hs j).2, smul_eq_mul, mul_one, Complex.ofReal_re]
    refine ⟨⟨fun j => ?_, ?_⟩, prob, fun j => ?_⟩
    · have p := (hs j).1.mul_mul_conjTranspose_same T
      rw [show Tᴴ = T from (invHerm rho).eq] at p
      exact p.smul (show 0 ≤ (w j : ℂ) from Complex.nonneg_iff.mpr ⟨(hw j).le,rfl⟩)
    · change ∑ j, (w j : ℂ) • (T * sigma j * T) = 1
      have k : ∑ j, (w j : ℂ) • (T * sigma j * T) = T * average w sigma * T := by
        simp only [average, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [k, ha, ← sq, ← Matrix.mul_assoc, l, Matrix.one_mul, r]
    · change ((effectProb (E j) rho : ℂ)⁻¹) • dualUnnormalized rho E j = _
      rw [prob, dual, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hw j).ne')]
  intro E he hn
  let D := dualUnnormalized rho E
  let w := fun b => effectProb (E b) rho
  have d (b) : (D b).PosSemidef := by
    have p := (he.1 b).mul_mul_conjTranspose_same S
    rw [show Sᴴ = S from (rootHerm rho).eq] at p
    exact p
  have tr (b) : (D b).trace = (w b : ℂ) :=
    Complex.ext (dualProb hr.1.posSemidef E b).symm (Complex.nonneg_iff.mp (d b).trace_nonneg).2.symm
  have pos (b) : 0 < w b := by
    have ge := (d b).trace_nonneg
    rw [tr] at ge
    have ge : 0 ≤ w b := (Complex.nonneg_iff.mp ge).1
    refine lt_of_le_of_ne ge fun e => hn b ?_
    have k := (d b).trace_eq_zero_iff.mp (by rw [tr, ← e, Complex.ofReal_zero])
    have c : T * D b * T = E b := cancel _
    simpa [k] using c.symm
  have tot : ∑ b, D b = rho := by
    change ∑ b, S * E b * S = _
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, he.2, Matrix.mul_one, sq]
  have norm b : (w b : ℂ) • dualStates rho E b = D b :=
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (pos b).ne') _
  refine ⟨pos, ⟨fun b => (pos b).le, ?_⟩, fun b => ⟨?_,?_⟩, ?_, ?_⟩
  · apply Complex.ofReal_injective
    change ((∑ b, w b : ℝ) : ℂ) = _
    simp only [Complex.ofReal_sum, ← tr, ← Matrix.trace_sum, tot, hr.2, Complex.ofReal_one]
  · exact (d b).smul (show 0 ≤ (w b : ℂ)⁻¹ by rw [← Complex.ofReal_inv]; exact Complex.nonneg_iff.mpr ⟨(inv_pos.mpr (pos b)).le,rfl⟩)
  · change ((w b : ℂ)⁻¹ • D b).trace = _
    rw [trace_smul, smul_eq_mul, tr, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pos b).ne')]
  · change ∑ b, (w b : ℂ) • dualStates rho E b = _
    simp only [norm, tot]
  · funext b
    change (w b : ℂ) • (T * dualStates rho E b * T) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, norm]
    exact cancel _

end
