-- Prove2me | solution 1 for GlobalTheory.exists_pow_mul_gs_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:28:20.140308+00:00
-- url     : https://prove2.me/submissions/41c05aba-9b82-4404-ab17-8c0f06230c92

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
namespace GlobalTheory
theorem _root_.solution {U : X.Opens} (hU : IsCompact (U : Set X)) (f x : Γ(X, U))
    (h : ∀ y ∈ X.basicOpen f, gs (𝟙 X) y U x = 0) :
    ∃ e : ℕ, ∀ y ∈ U, gs (𝟙 X) y U f ^ e * gs (𝟙 X) y U x = 0 := by
  obtain ⟨e, he⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hU x f
    (show resG X (X.basicOpen_le f) x = 0 from fn_ext fun y hy => by
      rw [gs_res _ y _ hy, gs_zero _ y _ hy]; exact h y hy)
  refine ⟨e, fun y hy => ?_⟩
  rw [← gs_pow _ y _ hy, ← gs_mul _ y _ hy, he, gs_zero _ y _ hy]
end GlobalTheory
