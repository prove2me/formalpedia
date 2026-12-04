-- Prove2me | solution 1 for GlobalTheory.LvT.WtSign.exists_shift_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:57.201164+00:00
-- url     : https://prove2.me/submissions/c95e5400-8148-486c-ab2c-406c269ee7e1

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
open GlobalTheory.Mem
namespace GlobalTheory.LvT.WtSign
theorem _root_.solution {R : Ranks} (P : HCParam R) :
    ∃ z : ℤ, -(((R.k : ℚ) - 1) / 2) < uLast (shift P z) ∧ eFirst (shift P z) < (R.k : ℚ) / 2 := by
  obtain ⟨z, hz⟩ := exists_int_gt (max (eFirst P) (1 - uLast P))
  have h1 := (le_max_left _ _).trans_lt hz
  have h2 := (le_max_right _ _).trans_lt hz
  have h3 : (0 : ℚ) ≤ R.k := by positivity
  refine ⟨z, ?_, ?_⟩
  · show _ < uLast P + z
    linarith
  · show eFirst P - z < _
    linarith
end GlobalTheory.LvT.WtSign
