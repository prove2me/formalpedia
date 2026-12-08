-- Prove2me | solution 1 for GlobalTheory.T.mem_besGrp_iff_mt_mul_x0_eq_x0_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:41:30.500156+00:00
-- url     : https://prove2.me/submissions/0dd96734-f982-4b1b-8ade-f77969849f24

import Mathlib
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePoint
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePointStatement
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_Unf_FB_besselGroup_action_fourierBesselBasePoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (σ : ℕ) (B : BesLev D σ), (∀ g : GA D B.V, g ∈ besGrp B.d B.o ↔ ∃ u ∈ UX D (σ + 1), mt B.V g ⬝ x0 B = x0 B ⬝ u.1) ∧ (∀ a a' : Mx D (σ + 1) (σ + 1), x0 B ⬝ a = x0 B ⬝ a' → a = a') ∧ ∀ g ∈ GQ B.V, ∀ u : UX D (σ + 1), mt B.V g ⬝ x0 B = x0 B ⬝ u.1.1 → u ∈ UXQ D (σ + 1) := by
  first | exact @GlobalTheory.Unf.FB.besselGroup_action_fourierBesselBasePoint | exact GlobalTheory.Unf.FB.besselGroup_action_fourierBesselBasePoint | (intros; apply GlobalTheory.Unf.FB.besselGroup_action_fourierBesselBasePoint <;> assumption)
end _root_.GlobalTheory.T
