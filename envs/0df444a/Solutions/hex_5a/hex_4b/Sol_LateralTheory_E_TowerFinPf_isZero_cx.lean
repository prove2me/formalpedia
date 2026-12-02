-- Prove2me | solution 1 for LateralTheory.E.TowerFinPf.isZero_cx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:45.643193+00:00
-- url     : https://prove2.me/submissions/31cbdfc5-bea4-47bd-88b3-d38934e0d405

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
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
namespace LateralTheory.E.TowerFinPf
theorem _root_.solution {K : Cx R} (h : ∀ i, IsZero (K.X i)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (h i).eq_of_src _ _
end LateralTheory.E.TowerFinPf
