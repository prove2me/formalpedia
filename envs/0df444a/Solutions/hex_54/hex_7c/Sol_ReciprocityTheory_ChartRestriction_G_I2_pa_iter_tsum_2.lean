-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.pa_iter_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:09:09.124027+00:00
-- url     : https://prove2.me/submissions/0606b9d8-1377-491a-b96d-41a4cd29135f

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Theorems.hex_1a.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_fderiv_bound
import Theorems.hex_59.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_tsum_hasFDeriv
import Theorems.hex_11.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_contDiff_of_diff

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
theorem _root_.solution (n : ℕ) : ∀ {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ),
    (∀ k, ContDiff ℂ (⊤ : ℕ∞) (G k)) →
    (∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k) →
    ∀ (m : Fin n → ι) (x : EuclideanSpace ℂ ι),
      HasSum (fun k => iteratedFDeriv ℂ n (G k) x (fun i => EuclideanSpace.single (m i) 1))
        (iteratedFDeriv ℂ n (fun y => ∑' k, G k y) x (fun i => EuclideanSpace.single (m i) 1)) := by
  induction n with
  | zero =>
    intro κ G hG hb m x
    simp only [iteratedFDeriv_zero_apply]
    obtain ⟨u, hu, hub⟩ := hb ‖x‖
    exact (Summable.of_norm_bounded hu fun k => hub k x le_rfl).hasSum
  | succ n ih =>
    intro κ G hG hb m x
    have hGd : ∀ k, Differentiable ℂ (G k) := fun k => (hG k).differentiable (by simp)
    set j := m (Fin.last n) with hj
    set G' : κ → EuclideanSpace ℂ ι → ℂ := fun k y => fderiv ℂ (G k) y (EuclideanSpace.single j 1)
      with hG'def
    have hG' : ∀ k, ContDiff ℂ (⊤ : ℕ∞) (G' k) := fun k =>
      ((hG k).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hb' : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G' k v‖ ≤ u k := by
      intro R
      obtain ⟨u, hu, hub⟩ := hb (R + 1)
      exact ⟨u, hu, pa_fderiv_bound G hGd R u hub j⟩
    have hS := pa_tsum_hasFDeriv G hGd hb
    have hSd : Differentiable ℂ (fun y => ∑' k, G k y) := fun y => (hS y).2.differentiableAt
    have hSc := pa_contDiff_of_diff hSd
    have hSj : (fun y => fderiv ℂ (fun y => ∑' k, G k y) y (EuclideanSpace.single j 1)) =
        fun y => ∑' k, G' k y := by
      funext y
      rw [(hS y).2.fderiv]
      exact (ContinuousLinearMap.apply ℂ ℂ (EuclideanSpace.single j (1 : ℂ))).map_tsum (hS y).1
    have key : iteratedFDeriv ℂ (n + 1) (fun y => ∑' k, G k y) x
        (fun i => EuclideanSpace.single (m i) 1) =
        iteratedFDeriv ℂ n (fun y => ∑' k, G' k y) x
          (fun i => EuclideanSpace.single (Fin.init m i) 1) := by
      rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply
        (hSc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (by exact_mod_cast le_top), ← hSj]
      rfl
    have hk : ∀ k, iteratedFDeriv ℂ (n + 1) (G k) x (fun i => EuclideanSpace.single (m i) 1) =
        iteratedFDeriv ℂ n (G' k) x (fun i => EuclideanSpace.single (Fin.init m i) 1) := by
      intro k
      rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply
        ((hG k).fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (by exact_mod_cast le_top)]
      rfl
    rw [key, show (fun k => iteratedFDeriv ℂ (n + 1) (G k) x (fun i => EuclideanSpace.single (m i) 1)) =
      fun k => iteratedFDeriv ℂ n (G' k) x (fun i => EuclideanSpace.single (Fin.init m i) 1)
      from funext hk]
    exact ih G' hG' hb' (Fin.init m) x
end ReciprocityTheory.ChartRestriction.G.I2
