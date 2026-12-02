-- Prove2me | solution 1 for UnitaryProducts.Prose.norm_center_lt_pi_of_open_turn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:34.577624+00:00
-- url     : https://prove2.me/submissions/e55635be-43dc-4957-9256-c68d38e7d7d4

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {α : ℝ}
    (hev : ∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π)) :
    ‖H - ((α + π : ℝ) : ℂ) • 1‖ < π := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ |hH.eigenvalues i - (α + π)|) Finset.univ_nonempty
  let r := |hH.eigenvalues i - (α + π)|
  have hr : r < π := by
    apply abs_lt.mpr
    constructor <;> linarith [(hev i).1, (hev i).2]
  have hbound := norm_sub_smul_one_le_of_eigenvalues hH (m := α + π - r) (w := 2 * r)
    (by dsimp [r]; positivity) (fun j ↦ ?_)
  · rw [show α + π - r + 2 * r / 2 = α + π by ring] at hbound
    exact hbound.trans_lt (by linarith)
  · have hj := abs_le.mp (hi j (Finset.mem_univ j))
    constructor <;> dsimp [r] at * <;> linarith [hj.1, hj.2]
end UnitaryProducts.Prose
