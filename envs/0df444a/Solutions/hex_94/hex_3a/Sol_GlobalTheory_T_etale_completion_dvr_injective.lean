-- Prove2me | solution 1 for GlobalTheory.T.etale_completion_dvr_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:34.171588+00:00
-- url     : https://prove2.me/submissions/4e0636ea-3359-485b-9c85-ca623b40f3c5

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionDvrInjective
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_50.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionDvrInjectiveStatement
import Theorems.hex_ba.hex_b3.Thm_GlobalTheory_cDvr_of_isEtaleCompletion
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A R : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing R] [IsDomain R] [IsLocalRing R] (φ : A →+* R), IsCN R → IsEtaleCompletion φ → CDvr R ∧ Function.Injective φ ∧ ∀ a b : A, Associated (φ a) (φ b) → Associated a b := by
  first | exact @GlobalTheory.cDvr_of_isEtaleCompletion | exact GlobalTheory.cDvr_of_isEtaleCompletion | (intros; apply GlobalTheory.cDvr_of_isEtaleCompletion <;> assumption)
end _root_.GlobalTheory.T
