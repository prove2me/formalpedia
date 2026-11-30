-- Prove2me | solution 1 for GlobalTheory.DetCondCheck.epsScale_fst_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:40.126763+00:00
-- url     : https://prove2.me/submissions/db91ae00-22a5-459f-b67b-7fff98270a9e

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
namespace GlobalTheory.DetCondCheck
theorem _root_.solution {k : Type} [Field k] (c : k) (x : DualNumber k) :
    (epsScale c x).fst = x.fst ∧ (epsScale c x).snd = c * x.snd := by
  constructor <;> simp [epsScale]
end GlobalTheory.DetCondCheck
