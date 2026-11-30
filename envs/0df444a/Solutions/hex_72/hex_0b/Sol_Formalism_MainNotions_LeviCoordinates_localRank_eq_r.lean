-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.localRank_eq_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:18:16.637509+00:00
-- url     : https://prove2.me/submissions/c3b9f99b-abc1-4742-b478-55fbc6366043

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : D7) : rk48 D.R.k D.R.rS = D.R.r := by
  have h1 := D.R.m_even
  have h2 := D.R.two_le_m
  obtain ⟨j, hj⟩ := h1
  show 2 * (D.R.m / 2 - 1) + D.R.k + 1 = D.R.k + D.R.m - 1
  omega
end Formalism.MainNotions.LeviCoordinates
