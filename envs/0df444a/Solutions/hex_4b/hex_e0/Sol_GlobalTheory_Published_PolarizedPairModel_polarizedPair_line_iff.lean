-- Prove2me | solution 1 for GlobalTheory.Published.PolarizedPairModel.polarizedPair_line_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:58:10.84829+00:00
-- url     : https://prove2.me/submissions/cbe2ed4f-371b-4755-8115-4e70e9cbcd24

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
import Theorems.hex_3d.hex_73.Thm_GlobalTheory_Published_PolarizedPairModel_dualIsConjBy_line_iff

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
theorem _root_.solution (ξ : HChar L) (χ : HChar (maximalRealSubfield L)) :
    PolarizedPair (line ξ) χ ↔ GlobalTheory.GalOfCusp.IsPolarized (line ξ) χ :=
  ⟨fun h => ⟨h.sign, (dualIsConjBy_line_iff _ _).1 h.dual⟩, fun h => ⟨h.sign, (dualIsConjBy_line_iff _ _).2 h.dual⟩⟩
end GlobalTheory.Published.PolarizedPairModel
