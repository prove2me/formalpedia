-- Prove2me | solution 1 for CrystallineSemistableComparison.pullR_genMap_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:34:18.390318+00:00
-- url     : https://prove2.me/submissions/2b6a827b-53ab-4bfc-b24c-c9ad1edce223

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Theorems.hex_46.hex_18.Thm_CrystallineSemistableComparison_pullR_id
import Theorems.hex_f3.hex_c1.Thm_CrystallineSemistableComparison_genMap_id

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
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (M : Model l K) (n : ℕ)
    (h : 𝟙 M.X ≫ M.p = M.p) : pullR n (Model.genMap (𝟙 M.X) h) (Model.genMap_q _ h) = LinearMap.id := by
  have key : ∀ (f : M.gen ⟶ M.gen) (_ : f = 𝟙 _) (h' : f ≫ M.q = M.q), pullR n f h' = LinearMap.id := by
    rintro f rfl h'
    exact pullR_id _ n h'
  exact key _ (genMap_id M h) _
end CrystallineSemistableComparison
