-- Prove2me | solution 1 for Formalism.BasicNotions.LevelStarExponents.Av5_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:00:02.224974+00:00
-- url     : https://prove2.me/submissions/20369217-6af0-4270-b048-beac5f02d2ee

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.LevelStarExponents
namespace Formalism.BasicNotions.LevelStarExponents
theorem _root_.solution (s : Scale) : Av5 s = Scale.A := by
  unfold Av5 hExp jG Scale.A
  have h1 := s.eps_lt
  rw [max_eq_left]
  push_cast
  linarith
end Formalism.BasicNotions.LevelStarExponents
