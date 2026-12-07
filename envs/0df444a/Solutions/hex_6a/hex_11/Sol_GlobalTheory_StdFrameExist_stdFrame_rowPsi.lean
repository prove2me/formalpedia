-- Prove2me | solution 1 for GlobalTheory.StdFrameExist.stdFrame_rowPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:11:36.796042+00:00
-- url     : https://prove2.me/submissions/59102952-4cfc-4d33-bb66-81d4015cc576

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevels
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Theorems.hex_b4.hex_fb.Thm_GlobalTheory_StdFrameExist_umax_iff
import Theorems.hex_11.hex_d1.Thm_GlobalTheory_StdFrameExist_ksph_iff
import Theorems.hex_0e.hex_9b.Thm_GlobalTheory_HeckeTrans_finE_unswap
import Theorems.hex_3e.hex_85.Thm_GlobalTheory_LevSplit_ksph_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.StdFrameExist
variable {D : D7}
variable {V : HSp D} {γ : GL (Fin V.rank) (Lev.EAf D)}
namespace GlobalTheory.StdFrameExist
theorem _root_.solution (hF : D.host.F = maximalRealSubfield D.host.E) (hV : Seed.FrmC.StdLat V) (h : IsOrthF V γ)
    (hγ : IntM (SI D) γ.1) (hγ' : IntM (SI D) (γ⁻¹).1) : StdFrame hF (rowPsi V γ h) := by
  refine ⟨⟨γ.1.map (GlobalTheory.HeckeTrans.unswap D), (γ⁻¹).1.map (GlobalTheory.HeckeTrans.unswap D), ?_, ?_, fun κ => ?_⟩, fun κ => ?_⟩
  · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← GlobalTheory.HeckeTrans.finE_unswap]
    show (finE V (psiF V γ h κ)).1.map _ = _
    rw [finE_psiF, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    rfl
  · have e : (rowPsi V γ h).ψ κ = psiF V γ h κ := rfl
    rw [e, umax_iff γ hγ hγ' κ, ksph_iff hV (psiF_mem h κ), finE_psiF]
end GlobalTheory.StdFrameExist
