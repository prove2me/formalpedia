-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations.IsGalRep.crys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:17:22.550452+00:00
-- url     : https://prove2.me/submissions/bb8dd364-ccdc-4ce1-b4e1-14d8063404ae

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
namespace IsGalRep
theorem _root_.solution {i : N.Loc} {a : ℕ} {π : A.CG a} {r : Rep N i a} (h : IsGalRep N A i π r)
    (w : PlE H) (hw : w ∈ placesOver H.E (N.l i)) (hu : A.unr (A.locG π w)) : A.IsCrysW i r w := by
  refine (A.wdOf_unrL i r w hw h.1 (h.2.2.2.1 w hw)).1 ?_
  rw [h.2.2.1 w]
  exact (A.unr_tw _ _).2 hu
end IsGalRep
end GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
