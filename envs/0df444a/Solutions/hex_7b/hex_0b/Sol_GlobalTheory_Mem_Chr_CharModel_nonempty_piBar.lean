-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.CharModel.nonempty_piBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:11:28.795717+00:00
-- url     : https://prove2.me/submissions/2aecb1c7-343e-41e9-bade-475ce43ace13

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_Mem_Chr_CharModel_exists_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr.CharModel
theorem _root_.solution : Nonempty (PiBar H) := by
  choose f hf using fun k : Fin 2 => exists_over H.K (H.g_prime k)
  exact ⟨⟨f, hf⟩⟩
end GlobalTheory.Mem.Chr.CharModel
