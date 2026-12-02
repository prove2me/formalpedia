-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.paD_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:22:24.206533+00:00
-- url     : https://prove2.me/submissions/4fd20dd1-0c47-4b5f-a4fa-7872f63e80be

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Theorems.hex_59.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_tsum_hasFDeriv
import Theorems.hex_54.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_iter_tsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ) (hG : ∀ k, ContDiff ℂ (⊤ : ℕ∞) (G k))
    (hb : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k) :
    Differentiable ℂ (fun v => ∑' k, G k v) ∧
      ∀ α : ι →₀ ℕ, HasSum (fun k => paD α (G k)) (paD α (fun v => ∑' k, G k v)) := by
  have hGd : ∀ k, Differentiable ℂ (G k) := fun k => (hG k).differentiable (by simp)
  refine ⟨fun y => (pa_tsum_hasFDeriv G hGd hb y).2.differentiableAt, fun α => ?_⟩
  unfold paD polyDeriv
  exact hasSum_sum fun m _ => (pa_iter_tsum _ G hG hb
    (fun i => (Finsupp.toMultiset m).toList.get (i.cast (Multiset.length_toList _).symm)) 0).mul_left _
end ReciprocityTheory.ChartRestriction.G.I2
