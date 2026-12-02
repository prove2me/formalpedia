-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.cycBc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:30:30.523234+00:00
-- url     : https://prove2.me/submissions/3a80f083-7708-4c96-b4b7-75791cc7005f

import Definitions.hex_8b.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremWithGenerator
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : StatCycBc := by
  intro ℓ Ek Ω O O' _ _ _ _ _ _ ε h g n ζ hζ
  obtain ⟨a, h1, h2⟩ := h g n ζ hζ
  refine ⟨a, h1, ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  refine Ideal.mem_span_singleton'.2 ⟨algebraMap O O' c, ?_⟩
  have h3 := congrArg (algebraMap O O') hc
  simpa [bcChar] using h3
end Formalism.RepresentationBoundsCohomology.SF
