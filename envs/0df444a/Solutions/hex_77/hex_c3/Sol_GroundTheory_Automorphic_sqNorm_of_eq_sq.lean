-- Prove2me | solution 1 for GroundTheory.Automorphic.sqNorm_of_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:51:26.464373+00:00
-- url     : https://prove2.me/submissions/afc59304-27c3-4cd1-b19b-2e5c389df701

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.LocalField ValuativeRel
variable {F : Type*} [Field F]
variable (h2 : (2 : F) ≠ 0)
include h2
namespace GroundTheory.Automorphic
theorem _root_.solution {s r : F} (hs : s = r ^ 2) (hr : r ≠ 0) (u : F) : SqNorm s u := by
  refine ⟨(1 + u) / 2, (u - 1) / (2 * r), ?_⟩
  rw [hs]
  field_simp
  ring
end GroundTheory.Automorphic
