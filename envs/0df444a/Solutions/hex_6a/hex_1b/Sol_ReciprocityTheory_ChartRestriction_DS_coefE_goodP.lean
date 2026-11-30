-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefE_goodP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:29:21.379361+00:00
-- url     : https://prove2.me/submissions/b43e73e9-7680-483e-93c8-fd1811e3cd86

import Definitions.hex_d7.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefDTensActPow
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Theorems.hex_fc.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_exists_orbit_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) {c : ℝ}
    (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) :
    CoefGood E V X (1 / (√2 * √(∑ a, ∑ b, ‖X a b‖ ^ 2) + 1)) := by
  intro v hv
  obtain ⟨a, ha, -, hs⟩ := exists_orbit_bound hσ hD hVf hVK hc hX hv
  refine ⟨a, ha, fun s hs' => hs |s| (abs_nonneg s) ?_⟩
  have hA : 0 ≤ √2 * √(∑ a, ∑ b, ‖X a b‖ ^ 2) := by positivity
  rw [lt_div_iff₀ (by positivity)] at hs'
  nlinarith [abs_nonneg s]
end ReciprocityTheory.ChartRestriction.DS
