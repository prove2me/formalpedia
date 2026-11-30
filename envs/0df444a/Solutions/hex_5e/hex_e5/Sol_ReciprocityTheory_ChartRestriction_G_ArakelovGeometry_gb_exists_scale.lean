-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:01:47.346862+00:00
-- url     : https://prove2.me/submissions/f6a2388f-5446-43b5-868b-e9ca37a2064d

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory Filter Topology
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {Δ : MvPolynomial (Fin (D + 1)) ℂ} (hΔ : Δ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y₀ : Fin D → ℂ, eval (c • (Fin.cons 1 y₀ : Fin (D + 1) → ℂ)) Δ ≠ 0 := by
  have h1 : Δ * X 0 ≠ 0 := mul_ne_zero hΔ (X_ne_zero _)
  obtain ⟨w, hw⟩ : ∃ w, eval w (Δ * X 0) ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact h1 (MvPolynomial.funext (fun w => by simpa using hne w))
  rw [eval_mul, eval_X] at hw
  have hw0 : w 0 ≠ 0 := right_ne_zero_of_mul hw
  refine ⟨w 0, hw0, fun i => w i.succ / w 0, ?_⟩
  have hw' : w 0 • (Fin.cons 1 (fun i => w i.succ / w 0) : Fin (D + 1) → ℂ) = w := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · first
      | (simp [hw0]; done)
      | (simp; field_simp)
  rw [hw']
  exact left_ne_zero_of_mul hw
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
