-- Prove2me | solution 1 for LateralTheory.E.TowerFinPf.dist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:41.319151+00:00
-- url     : https://prove2.me/submissions/2b05b058-5f71-49e5-8687-6efe41ffde9b

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.TowerFinPf
theorem _root_.solution (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) :
    CochainComplex.trianglehOfDegreewiseSplit (MainNotions K a hK) (spl K a hK) ∈ distTriang _ :=
  (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2 ⟨_, _, ⟨Iso.refl _⟩⟩
end LateralTheory.E.TowerFinPf
