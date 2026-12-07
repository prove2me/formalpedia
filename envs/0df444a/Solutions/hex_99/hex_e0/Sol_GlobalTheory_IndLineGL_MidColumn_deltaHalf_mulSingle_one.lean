-- Prove2me | solution 1 for GlobalTheory.IndLineGL.MidColumn.deltaHalf_mulSingle_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:51.528411+00:00
-- url     : https://prove2.me/submissions/4176d997-c67c-4331-90f3-6f4e57da330d

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_07.hex_65.Thm_GlobalTheory_IndLineGL_MidColumn_modExp_three_one
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.MidColumn
theorem _root_.solution (d : Fin 3 → ℕ) (h : GL (Fin (d 1)) k) :
    deltaHalf k (fun j : Fin 3 => Fin (d j)) (Pi.mulSingle (M := fun j : Fin 3 => GL (Fin (d j)) k) 1 h) =
      absPow k ((((d 2 : ℕ) : ℂ) - (d 0 : ℕ)) / 2) (Matrix.GeneralLinearGroup.det h) := by
  rw [deltaHalf_apply, Fin.prod_univ_three, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), Pi.mulSingle_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    map_one, map_one, map_one, map_one, one_mul, mul_one, modExp_three_one]
  congr 2
  push_cast
  ring
end GlobalTheory.IndLineGL.MidColumn
