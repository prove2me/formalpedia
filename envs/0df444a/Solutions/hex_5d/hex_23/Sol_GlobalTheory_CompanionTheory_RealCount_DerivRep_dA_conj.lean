-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.dA_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:33.960955+00:00
-- url     : https://prove2.me/submissions/0658ca94-3107-4613-aac9-6d5314abcf5a

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_28.hex_c9.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_hasDeriv_dA
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
theorem _root_.solution (hρ : Continuous ρ) (k : (Un n)) {X : (Mn n)} (hX : Xᴴ = -X)
    (h : ((k : (Mn n)) * X * star (k : (Mn n)))ᴴ = -((k : (Mn n)) * X * star (k : (Mn n)))) :
    dA ρ ((k : (Mn n)) * X * star (k : (Mn n))) h = ρ k * dA ρ X hX * ρ k⁻¹ := by
  have hd := hasDeriv_dA hρ X hX
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ H H H (ρ k)).comp ((ContinuousLinearMap.compL ℂ H H H).flip (ρ k⁻¹))
  have h2 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have h3 : (fun t : ℝ => ρ (eU ((k : (Mn n)) * X * star (k : (Mn n))) h t)) =
      (L.restrictScalars ℝ) ∘ fun t : ℝ => ρ (eU X hX t) := by
    funext t
    have e : eU ((k : (Mn n)) * X * star (k : (Mn n))) h t = k * eU X hX t * k⁻¹ := by
      apply Subtype.ext
      show NormedSpace.exp ((t : ℂ) • ((k : (Mn n)) * X * star (k : (Mn n)))) =
        (k : (Mn n)) * NormedSpace.exp ((t : ℂ) • X) * star (k : (Mn n))
      have hi : (k : (Mn n))⁻¹ = star (k : (Mn n)) := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.1 k.2)
      have hu : IsUnit (k : (Mn n)) := IsUnit.of_mul_eq_one _ (Matrix.mem_unitaryGroup_iff.1 k.2)
      rw [← hi, ← Matrix.exp_conj _ _ hu, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, map_mul, map_mul]
    rfl
  unfold dA
  rw [h3]
  exact h2.deriv
end GlobalTheory.CompanionTheory.RealCount.DerivRep
