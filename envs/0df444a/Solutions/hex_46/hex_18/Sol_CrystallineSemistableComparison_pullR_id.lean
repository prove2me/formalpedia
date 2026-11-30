-- Prove2me | solution 1 for CrystallineSemistableComparison.pullR_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:17.900132+00:00
-- url     : https://prove2.me/submissions/b2f1cafe-4f88-41f8-82bc-5b90fa80655e

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Theorems.hex_f9.hex_7d.Thm_CrystallineSemistableComparison_catH_pull_eq_id
import Theorems.hex_98.hex_cd.Thm_CrystallineSemistableComparison_smMor_id_functor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.LogCris
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution {K : Type} [CommRing K] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    (h : 𝟙 X ≫ p = p) : pullR n (𝟙 X) h = LinearMap.id :=
  catH_pull_eq_id _ (smMor_id_functor p h) (fun _ _ => HEq.rfl) n
end CrystallineSemistableComparison
