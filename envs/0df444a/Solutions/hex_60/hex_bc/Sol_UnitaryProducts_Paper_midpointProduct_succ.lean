-- Prove2me | solution 1 for UnitaryProducts.Paper.midpointProduct_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:55.139503+00:00
-- url     : https://prove2.me/submissions/d5d9f46d-b877-446b-81bd-88f104b31d4f

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (A : ℝ → 𝕄) (n : ℕ) (t : ℕ → ℝ) :
    midpointProduct A (n + 1) t =
      UnitaryProducts.evol (A ((t n + t (n + 1)) / 2)) (t (n + 1) - t n) *
        midpointProduct A n t := by
  -- The first `n` durations of the checkpoints `t₀, …, t_{n+1}` are those of `t₀, …, t_n`.
  have hcongr : ∀ k ≤ n,
      UnitaryProducts.pieceProduct (UnitaryProducts.scheduleDuration t (n + 1))
        (fun j ↦ id (A ((t j + t (j + 1)) / 2))) k =
      UnitaryProducts.pieceProduct (UnitaryProducts.scheduleDuration t n)
        (fun j ↦ id (A ((t j + t (j + 1)) / 2))) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [UnitaryProducts.pieceProduct]
      rw [ih (Nat.le_of_succ_le hk), UnitaryProducts.scheduleDuration,
        UnitaryProducts.scheduleDuration, if_pos (show k < n + 1 by omega),
        if_pos (show k < n by omega)]
  unfold midpointProduct UnitaryProducts.heldProduct
  simp only [UnitaryProducts.pieceProduct]
  rw [hcongr n le_rfl, UnitaryProducts.scheduleDuration, if_pos (Nat.lt_succ_self n)]
  rfl
end UnitaryProducts.Paper
