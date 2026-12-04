-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.sset_of_sloc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:31:12.714479+00:00
-- url     : https://prove2.me/submissions/311ddeed-dfb3-415e-9a28-e81e2285586d

import Mathlib
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_0c.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SsetOfSloc
import Theorems.hex_e8.hex_79.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_qcs_e
import Theorems.hex_18.hex_b2.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_qics_span
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_7b.hex_a3.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_Tm_mem
import Theorems.hex_b6.hex_0b.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_zc_eq
import Theorems.hex_6b.hex_44.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_fwd
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b2.hex_c9.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_transpC__ec58e5e52c54


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (C : Choice X θ) (τ : D.what₂.Tau) (u : D.what₂.Word) (x : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
    (hx : x ∈ Formalism.L2.SG.Pf.WuDec.Sloc X u (vOf X τ)) :
    Matrix.of (Tm C τ x) ∈ Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by
  have h1 := (transpC' C τ).1
  have h2 := (transpC' C τ).2.1
  refine Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.fwd _ _ (Tm_mem C τ x) (Formalism.L2.SG.Pf.zTr C u τ).1 ⟨fun a => ?_, ?_⟩
  · have hM : (Matrix.of (Tm C τ x) - 1) *ᵥ Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.stdX D.R.k D.R.rS a =
        cfS D ^ (D.R.rS - (a : ℕ)) • (Qics C τ *ᵥ ((uMat x - 1) *ᵥ rv X.B.I (vOf X τ) (X.eR a))) := by
      show (Qics C τ * uMat x * Qcs C τ - 1) *ᵥ bvec (eI D.R.k D.R.rS a) = _
      rw [show Qics C τ * uMat x * Qcs C τ - 1 = Qics C τ * (uMat x - 1) * Qcs C τ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1], ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        qcs_e C τ a, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hM]
    exact Submodule.smul_mem _ _ (qics_span C τ a.val _ (hx.1 a))
  · have hz : Qcs C τ *ᵥ zB X (C.Qi τ) u τ = rv X.B.I (vOf X τ) (X.zR u) := by
      rw [← zc_eq C u τ, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have hM : (Matrix.of (Tm C τ x) - 1) *ᵥ zB X (C.Qi τ) u τ =
        Qics C τ *ᵥ ((uMat x - 1) *ᵥ rv X.B.I (vOf X τ) (X.zR u)) := by
      show (Qics C τ * uMat x * Qcs C τ - 1) *ᵥ zB X (C.Qi τ) u τ = _
      rw [show Qics C τ * uMat x * Qcs C τ - 1 = Qics C τ * (uMat x - 1) * Qcs C τ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1], ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz]
    rw [hM]
    exact qics_span C τ D.R.rS _ hx.2
end Formalism.L2.SG.RealObj.EnergyConvJ
