-- Prove2me | solution 1 for UpperTheory.Top.objC_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:50:54.131238+00:00
-- url     : https://prove2.me/submissions/07309419-e90f-455a-804b-cfadc6b9dbee

import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrimeUnconditional
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfPrimesRel
import Definitions.hex_c6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesInProgressionsRelativeError
import Definitions.hex_a9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowShareRequirementClosedFormProofStatement
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatumStatement
import Definitions.hex_af.hex_30.Def_Development_AutomorphicArithmetic_CharacterBoxes_SmallestPrimePolynomialBound
import Definitions.hex_00.hex_ce.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostWW
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicArithmetic_CharacterBoxes_KitS
import Definitions.hex_c7.hex_7f.Def_Development_AutomorphicArithmetic_CharacterBoxes_DesignS
import Definitions.hex_67.hex_8d.Def_Development_AutomorphicArithmetic_CharacterBoxes_ObjCTrue
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_34.hex_f1.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_d0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open UpperTheory UpperTheory.Top
namespace UpperTheory.Top
theorem _root_.solution {Q : Par → PtProp} (h : ObjCP Q) : DC.ObjC (fun _ _ _ _ _ _ _ _ _ => True) := by
  obtain ⟨ε0, h0, h⟩ := h
  refine ⟨ε0, h0, fun eps C8 C5 c6 Cb a1 a2 a3 a4 => ?_⟩
  obtain ⟨K0, h⟩ := h eps C8 C5 c6 Cb a1 a2 a3 a4
  refine ⟨K0, fun C b1 b2 b3 => ?_⟩
  obtain ⟨c1, h⟩ := h C b1 b2 b3
  refine ⟨c1, fun cD hcD => ?_⟩
  obtain ⟨c2, h⟩ := h cD hcD
  refine ⟨c2, fun ch hch => ?_⟩
  obtain ⟨x0, h⟩ := h ch hch
  refine ⟨x0, fun s R H q0 a b M c u0 d1 d2 d3 d4 d5 d0 d6 d7 d8 d9 => ?_⟩
  obtain ⟨p, e1, e2, e3, e4, e5, -⟩ := h s R H q0 a b M c u0 d1 d2 d3 d4 (by rw [← b2] at d5; exact d5) d0 d6 d7 d8 d9
  exact ⟨p, e1, e2, e3, e4, e5, trivial⟩
end UpperTheory.Top
