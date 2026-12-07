-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.gZSch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:36.078363+00:00
-- url     : https://prove2.me/submissions/5dfee8fd-cbfd-432e-9554-1e8abe24dfe8

import Definitions.hex_54.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GCSchB
import Definitions.hex_4a.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GCSch
import Theorems.hex_60.hex_39.Thm_PositivityTheory_Rg_Sw_Glob_gCSch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open GCSchH
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : GZSch := by
  intro m n ε t c hc htc Z hZ
  show IsSch (gC ε t c Z Zᴴ)
  exact gCSch m n ε t c hc htc Z Zᴴ hZ (by rw [Matrix.conjTranspose_conjTranspose]; exact hZ)
end PositivityTheory.Rg.Sw.Glob
