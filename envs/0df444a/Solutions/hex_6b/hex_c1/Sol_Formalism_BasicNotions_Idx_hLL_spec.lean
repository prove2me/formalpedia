-- Prove2me | solution 1 for Formalism.BasicNotions.Idx.hLL_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:31:09.155378+00:00
-- url     : https://prove2.me/submissions/af42581d-b675-46d2-808c-30a2e6ad6a34

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7)
namespace Formalism.BasicNotions.Idx
theorem _root_.solution (h : HermRat D) (μ : D.what₂.Tup) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (x y : D.what₂.MtL μ j) :
    D.what₂.embLL (hLL D μ j x y) = inner ℂ (D.what₂.jMt μ j x) (D.what₂.jMt μ j y) := by
  unfold hLL
  rw [dif_pos (h μ j h1 h2 x y)]
  exact (h μ j h1 h2 x y).choose_spec
end Formalism.BasicNotions.Idx
