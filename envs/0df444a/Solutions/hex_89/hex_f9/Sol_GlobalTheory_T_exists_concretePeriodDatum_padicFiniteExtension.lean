-- Prove2me | solution 1 for GlobalTheory.T.exists_concretePeriodDatum_padicFiniteExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:31:41.35752+00:00
-- url     : https://prove2.me/submissions/1f4170c3-0517-4213-8810-cade89d4169b

import Mathlib
import Definitions.hex_1c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConcretePeriodDatumPadicFiniteExtension
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_ed.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConcretePeriodDatumPadicFiniteExtensionStatement
import Theorems.hex_23.hex_db.Thm_GlobalTheory_MemLoc_PdEx_exists_realPD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ (C : Core l) (K : FinExt l), ∃ PD, IsRealPD C K PD := by
  first | exact @GlobalTheory.MemLoc.PdEx.exists_realPD | exact GlobalTheory.MemLoc.PdEx.exists_realPD | (intros; apply GlobalTheory.MemLoc.PdEx.exists_realPD <;> assumption)
end _root_.GlobalTheory.T
