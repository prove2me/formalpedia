-- Prove2me | solution 1 for UpperTheory.Top.recS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:20:33.641523+00:00
-- url     : https://prove2.me/submissions/cde5e899-0a2e-49f2-bd4e-1d69fd85a3ee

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
import Theorems.hex_98.hex_85.Thm_UpperTheory_Top_objC_true
import Theorems.hex_c4.hex_f6.Thm_GlobalTheory_EX_normPrimes_and_levelPrime_unconditional
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_EX_smallPrimeOne_of_primesRel
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_61.hex_51.Thm_GlobalTheory_Lin_primesRel_holds
import Theorems.hex_f7.hex_60.Thm_GlobalTheory_T_existsObjects_of_admissibleTwistDatum
import Theorems.hex_02.hex_ee.Thm_GlobalTheory_T_windowShareRequirementClosedForm_proof
import Theorems.hex_e9.hex_11.Thm_UpperTheory_Top_designS
import Theorems.hex_12.hex_44.Thm_UpperTheory_Top_hostQ
import Theorems.hex_5c.hex_0e.Thm_UpperTheory_Top_hostWW
import Theorems.hex_ce.hex_b2.Thm_UpperTheory_Top_kitS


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
theorem _root_.solution (QO : Par → ∀ D : D7, Obj D → Prop) (cT : ℝ → ℝ → ℝ) (hR : DC.MinkDiv → RecExP (fun κ => DQ.withQD (QO κ)))
    (hM : DC.MinkDiv) : ExD (clsP QO) cT := by
  intro la G hla hH
  have hS : SmallPrimeOne := GlobalTheory.EX.smallPrimeOne_of_primesRel GlobalTheory.Lin.primesRel_holds
  have hO := GlobalTheory.T.existsObjects_of_admissibleTwistDatum _ GlobalTheory.EX.normPrimes_and_levelPrime_unconditional.2 (hR hM)
  have hW : DC.HostWW la G.req := hostWW _ la _ hla (hostQ hS la G hH) (objC_true hO) GlobalTheory.T.windowShareRequirementClosedForm_proof
  exact designS (fun κ => ptO (DQ.withQD (QO κ))) cT la G hla hM (kitS _ la G hW hO)
end UpperTheory.Top
