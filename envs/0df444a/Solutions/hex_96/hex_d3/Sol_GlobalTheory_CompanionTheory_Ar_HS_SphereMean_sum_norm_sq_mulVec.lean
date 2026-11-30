-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HS.SphereMean.sum_norm_sq_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:53.669697+00:00
-- url     : https://prove2.me/submissions/ec30046e-2a4f-452c-aab5-6398cdbb1e05

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
variable {N k : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HS.SphereMean
theorem _root_.solution {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (x : Fin N → ℂ) :
    ∑ i, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have key : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hsq : ∀ y : Fin N → ℂ, ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
    intro y
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  exact_mod_cast (hsq (U *ᵥ x)).trans (key.trans (hsq x).symm)
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean
