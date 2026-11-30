-- Prove2me | solution 1 for Formalism.BasicNotions.rdE_pos_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:57:18.946805+00:00
-- url     : https://prove2.me/submissions/c6e3c85b-93e7-4e6b-9544-49f28b53a9ed

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
open NumberField LevelStarExponents
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) :
    0 < D.host.rdE ∧ D.host.rdE ≤ (D.host.QS : ℝ) / 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d) := by
  have hd : (0 : ℝ) < D.host.d := by exact_mod_cast D.host.hyp.2.1.pos
  obtain ⟨h1, h2, -⟩ := factRd D.R D.host
  exact ⟨lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.2 hd)) h1, h2⟩
end Formalism.BasicNotions
