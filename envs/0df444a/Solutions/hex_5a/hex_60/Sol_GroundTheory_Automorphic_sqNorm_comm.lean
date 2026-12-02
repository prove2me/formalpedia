-- Prove2me | solution 1 for GroundTheory.Automorphic.sqNorm_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:57:01.61667+00:00
-- url     : https://prove2.me/submissions/0acc0cc5-2fb8-4b80-b94a-2ad735e0ff50

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm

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
theorem _root_.solution {s u : F} (hs : s ≠ 0) (hu : u ≠ 0) : SqNorm s u ↔ SqNorm u s :=
  ⟨SqNorm.symm h2 hu, SqNorm.symm h2 hs⟩
end GroundTheory.Automorphic
