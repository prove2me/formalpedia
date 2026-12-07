-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.UX_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:52:04.751893+00:00
-- url     : https://prove2.me/submissions/f4a8b8e1-c9f6-4a45-94dc-a8af104316e4

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_35.hex_60.Thm_GlobalTheory_MixPer_mem_UX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (u : UX D 1) : u = 1 := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact ((mem_UX.1 u.2) 0 0).2
end GlobalTheory.MixPer.Check
