-- Prove2me | solution 1 for LateralTheory.E.LeafOneSpecPf.res_neg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:59.649562+00:00
-- url     : https://prove2.me/submissions/bc98c542-091d-48a6-a6ba-2a92063592ac

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneSpecPf
open LateralTheory.E.CupProductRingLaws
namespace LateralTheory.E.LeafOneSpecPf
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (n : ℤ) (hn : n < 0) : IsZero ((res R F).X n) := by
  unfold res
  unfold InjectiveResolution.cochainComplex
  apply HomologicalComplex.isZero_extend_X
  rintro i rfl
  change ((i : ℤ)) < 0 at hn
  omega
end LateralTheory.E.LeafOneSpecPf
