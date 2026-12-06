-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.tens_of_isNef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:23:53.95077+00:00
-- url     : https://prove2.me/submissions/2e8e6d2b-a301-49d2-a020-a2f3e2dc1bb5

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_f9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIsPsEffAndBigTensNef
import Definitions.hex_0e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensOfForallIsPsEff
import Definitions.hex_62.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensOfIsNef
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_9d.hex_1c.Thm_GlobalTheory_IsAmpleLB_tens_of_forall_isPsEff
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_70.hex_90.Thm_GlobalTheory_IsNef_isPsEff
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_IsNef_pull_of_isClosedImmersion
import Theorems.hex_47.hex_2f.Thm_GlobalTheory_appTop_algebraMap_along
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution : GlobalTheory.Published.NefNumerics → ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Sp k), IsProjOver f → ∀ A N : LB X, GlobalTheory.IsAmpleLB A → (letI := GlobalTheory.algebraΓOfHom f; GlobalTheory.IsNef k N) → GlobalTheory.IsAmpleLB (GlobalTheory.CechPic.tens A N) := by
  intro h k _ X f hf A N hA hN
  letI := GlobalTheory.algebraΓOfHom f
  refine IsAmpleLB.tens_of_forall_isPsEff k X f hf A N hA hN.isLB fun Z hZ => ?_
  haveI := isIntegral_red hZ
  letI := algebraΓAlong k (redι Z)
  have hi := appTop_algebraMap_along k (redι Z)
  have hp : IsProjOver (strHom k X) := by rwa [strHom_eq (f := f) fun _ => rfl]
  have hp' : IsProjOver (strHom k (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) := by
    obtain ⟨n, e, he, hs⟩ := hp
    exact ⟨n, redι Z ≫ e, inferInstance, by rw [Category.assoc, hs, comp_strHom hi]⟩
  exact IsNef.isPsEff h k _ hp' _ (hN.pull_of_isClosedImmersion (redι Z) hi)
end IsAmpleLB
end GlobalTheory
