-- Prove2me | solution 1 for GlobalTheory.T.close_part_of_size_low_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:08.138229+00:00
-- url     : https://prove2.me/submissions/a0026fb4-b5a8-4a33-9619-8301569ed494

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosePartOfSizeLowClose
import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InSOfParts
import Definitions.hex_00.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosePartOfSizeLowCloseStatement
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_RegEst_closePart_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SizeSt → LowSt → CloseSt → OnObj fun _ _ _ T _ _ => ∀ c, GlobalTheory.RegEst.ClosePart (T.F c) := by
  first | exact @GlobalTheory.RegEst.closePart_of_steps | exact GlobalTheory.RegEst.closePart_of_steps | (intros; apply GlobalTheory.RegEst.closePart_of_steps <;> assumption)
end _root_.GlobalTheory.T
