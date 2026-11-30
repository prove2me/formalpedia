-- Prove2me | solution 1 for GlobalTheory.MomCrit.eval_descPochhammer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:08.978314+00:00
-- url     : https://prove2.me/submissions/f7be7a8a-0c96-4dbd-99c5-2ffa53ec86f0

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {κ : Type} (a : κ → ℤ_[q]) (i : κ) (k : ℕ) :
    MvPolynomial.eval₂Hom (ι : ℂ →+* ℂ_[q]) (fun i => zc (a i))
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ k)) =
      (k.factorial : ℂ_[q]) * zc (Ring.choose (a i) k) := by
  have h1 : MvPolynomial.eval₂Hom (ι : ℂ →+* ℂ_[q]) (fun i => zc (a i))
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ k)) =
      ∏ r ∈ Finset.range k, (zc (a i) - r) := by
    induction k with
    | zero => simp
    | succ k ih => rw [descPochhammer_succ_right, map_mul, map_mul, ih, Finset.prod_range_succ]; simp
  have h2 : ∀ k : ℕ, (descPochhammer ℤ k).smeval (a i) = ∏ r ∈ Finset.range k, (a i - r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.smeval_sub, Polynomial.smeval_natCast]
  have h3 := Ring.descPochhammer_eq_factorial_smul_choose (a i) k
  rw [h2] at h3
  have h4 := congrArg ((algebraMap ℚ_[q] ℂ_[q]).comp PadicInt.Coe.ringHom) h3
  rw [h1]
  simp only [map_prod, map_sub, map_natCast, map_nsmul] at h4
  rw [nsmul_eq_mul] at h4
  exact h4
end GlobalTheory.MomCrit
