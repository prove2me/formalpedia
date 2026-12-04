-- Prove2me | solution 1 for GlobalTheory.Published.PolarizedPairModel.hyp_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:09:21.363729+00:00
-- url     : https://prove2.me/submissions/f93e7af1-c55c-43dc-ac6f-357f08e6f15c

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
import Theorems.hex_4b.hex_e0.Thm_GlobalTheory_Published_PolarizedPairModel_polarizedPair_line_iff
import Theorems.hex_39.hex_fc.Thm_GlobalTheory_GalOfCusp_isPolarized_triv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PolarizedPairModel
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.Published.PolarizedPairModel
theorem _root_.solution : (CG.mk (line (1 : HChar L))).IsRegAlg ∧
    PolarizedPair (line (1 : HChar L)) (GlobalTheory.GalOfCusp.quadChar L ^ 1) := by
  rw [polarizedPair_line_iff, line, CuspSub.twist_one]
  exact GlobalTheory.GalOfCusp.isPolarized_triv.symm
end GlobalTheory.Published.PolarizedPairModel
