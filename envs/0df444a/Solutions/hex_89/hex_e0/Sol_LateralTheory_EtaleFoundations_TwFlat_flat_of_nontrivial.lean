-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwFlat.flat_of_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:01:52.472213+00:00
-- url     : https://prove2.me/submissions/03aee612-fa4c-4176-bd37-94ac76abf0e5

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_fb.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSheafFlat
import Definitions.hex_cc.hex_ff.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsFlatOfQuotientIso
import Theorems.hex_9b.hex_2a.Thm_LateralTheory_EtaleFoundations_TwFlat_phi_theta
import Theorems.hex_75.hex_57.Thm_LateralTheory_EtaleFoundations_TwFlat_theta_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
set_option linter.unusedSectionVars false
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwFlat
open GlobalTheory.EtC
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A]
namespace LateralTheory.EtaleFoundations.TwFlat
theorem _root_.solution [Nontrivial A] (i : ℤ) :
    Module.Flat (ULift.{1} (ZMod q)) ((Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A) :=
  Module.Flat.of_linearEquiv (LinearEquiv.ofLinearMap (phi i) (theta i) (phi_theta i) (theta_phi i))
end LateralTheory.EtaleFoundations.TwFlat
