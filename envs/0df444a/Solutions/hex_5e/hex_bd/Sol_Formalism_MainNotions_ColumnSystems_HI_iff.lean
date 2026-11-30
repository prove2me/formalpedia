-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.HI_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:41:11.296802+00:00
-- url     : https://prove2.me/submissions/2da6d2c2-ba94-4ee3-a7e7-2bfe5be48065

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems
theorem _root_.solution {C0 CYb Cde Ck CD Cb : ℝ} {X : Loc} :
    HI C0 CYb Cde Ck CD Cb X ↔ WindowHypotheses C0 CYb Cde Ck CD Cb X ∧ InWin 0 0 X := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12, h13, h14, h15, h16, h17, h19, h20, h21, h22, h23, h24,
      h25, h26, h27⟩, fun s hs => ⟨(h9 s hs).1, by linarith [(h9 s hs).2]⟩,
      fun s hs => ⟨(h18 s hs).1, by linarith [(h18 s hs).2]⟩⟩
  · rintro ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g10, g11, g12, g13, g14, g15, g16, g17, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩, g9, g18⟩
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, fun s hs => ⟨(g9 s hs).1, by linarith [(g9 s hs).2]⟩, g10, g11, g12,
      g13, g14, g15, g16, g17, fun s hs => ⟨(g18 s hs).1, by linarith [(g18 s hs).2]⟩, g19, g20, g21, g22, g23,
      g24, g25, g26, g27⟩
end Formalism.MainNotions.ColumnSystems
