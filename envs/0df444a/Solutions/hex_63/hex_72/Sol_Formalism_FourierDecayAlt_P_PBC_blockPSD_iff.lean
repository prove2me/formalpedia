-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.blockPSD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:10:32.067179+00:00
-- url     : https://prove2.me/submissions/56573a49-c8f6-44c5-80cf-8f639a6e8170

import Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
import Definitions.hex_9f.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCGlob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution {α : Type} (Y : Finset α) (a w b : α → α → ℂ) :
    KB.BlockPSD Y Y a w b ↔ TB.PSDOn (Y.disjSum Y) (blk a w b) := by
  unfold KB.BlockPSD
  constructor <;> intro h <;> convert h using 1 <;> funext x y <;>
    rcases x with p | p <;> rcases y with q | q <;> rfl
end Formalism.FourierDecayAlt.P.PBC
