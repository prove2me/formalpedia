-- Prove2me | solution 1 for GlobalTheory.ThetaCone.isPrime_and_ringKrullDim_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:29.06005+00:00
-- url     : https://prove2.me/submissions/8b758306-af7a-47b4-8ced-b861328845df

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ThetaConeIdealIsPrimeAndRingKrullDimLe
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_ca.hex_ad.Thm_GlobalTheory_ThetaCone_isHomogeneous
import Theorems.hex_9b.hex_15.Thm_GlobalTheory_ThetaCone_finrank_quotPiece_le
import Theorems.hex_88.hex_77.Thm_GlobalTheory_ProjCut_ringKrullDim_eq_natDegree_idealHilbertPoly
import Theorems.hex_2b.hex_a1.Thm_GlobalTheory_degree_le_of_eventually_eval_nat
import Theorems.hex_b6.hex_bb.Thm_GlobalTheory_eventually_finrank_quotPiece
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_eventually_idealHilbertPoly_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.ThetaCone
open MvPolynomial Filter Topology Module ReciprocityTheory.ChartRestriction.G.AR.Up.IntPf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.ThetaCone
theorem _root_.solution [Finite ι] [FiniteDimensional ℂ E] {φ : ι → E → ℂ}
    (hφ : ∀ c, Differentiable ℂ (φ c)) (hne : ∃ c, φ c ≠ 0) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ F, F ∈ I ↔ ∀ (t : ℂ) (z : E), eval (fun c => t * φ c z) F = 0) {g N : ℕ}
    (hB : ∀ d, 1 ≤ d → ∀ (r : ℕ) (F : Fin r → MvPolynomial ι ℂ), (∀ k, (F k).IsHomogeneous d) →
      LinearIndependent ℂ (fun k z => eval (fun c => φ c z) (F k)) → r ≤ (N * d) ^ g) :
    I.IsPrime ∧ ringKrullDim (MvPolynomial ι ℂ ⧸ I) ≤ (g + 1 : ℕ) := by
  classical
  have hprime := isPrime hφ hI
  have hhom := isHomogeneous hI
  obtain ⟨c, hc⟩ := hne
  have hX : ∃ i, X i ∉ I :=
    ⟨c, fun hmem => hc (funext fun z => by simpa using (hI _).mp hmem 1 z)⟩
  refine ⟨hprime, ?_⟩
  have := hprime
  rw [ProjCut.ringKrullDim_eq_natDegree_idealHilbertPoly hhom hX]

  have hle : (idealHilbertPoly I).degree ≤
      (Polynomial.C ((N : ℚ) ^ g) * Polynomial.X ^ g).degree := by
    apply degree_le_of_eventually_eval_nat (eventually_idealHilbertPoly_nonneg hhom)
    filter_upwards [eventually_finrank_quotPiece hhom, Filter.eventually_ge_atTop 1]
      with n hn hn1
    rw [← hn]
    have hb := finrank_quotPiece_le hI (hB n hn1)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← mul_pow]
    exact_mod_cast hb
  have hdeg : (idealHilbertPoly I).natDegree ≤ g :=
    Polynomial.natDegree_le_of_degree_le (hle.trans (Polynomial.degree_C_mul_X_pow_le _ _))
  exact_mod_cast (show (idealHilbertPoly I).natDegree + 1 ≤ g + 1 by omega)
end GlobalTheory.ThetaCone
