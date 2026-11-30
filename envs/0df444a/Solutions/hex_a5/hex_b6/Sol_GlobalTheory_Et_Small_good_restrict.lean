-- Prove2me | solution 1 for GlobalTheory.Et.Small.good_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:56:47.524862+00:00
-- url     : https://prove2.me/submissions/08dca2c3-63ed-417e-a453-93f1aff67650

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Theorems.hex_8a.hex_91.Thm_GlobalTheory_Et_Small_good_over
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_Et_Small_good_small
import Theorems.hex_0d.hex_6b.Thm_GlobalTheory_Et_Small_good_forget

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable (R : Type) [CommRing R]
namespace GlobalTheory.Et.Small
theorem _root_.solution [Module.Flat ℤ R] (X : Scheme.{0}) : Good (restrict R X) :=
  (good_forget _ _).comp ((good_over _ X).comp (good_small X))
end GlobalTheory.Et.Small
