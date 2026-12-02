-- Prove2me | solution 1 for UnitaryProducts.PaperProof.odd_resonant_runtimes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:46.610682+00:00
-- url     : https://prove2.me/submissions/74597b34-df69-4d23-966e-0a654a4d9f7b

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {ω : ℝ} {q m : ℕ} (hq : 0 < q)
    (hres : (q : ℝ) * ω = (2 * m + 1) * π) :
    (∀ k : ℕ, 0 < q * (2 * k + 1) ∧
      ((q * (2 * k + 1) : ℕ) : ℝ) * ω =
        (2 * ((2 * m * k + m + k : ℕ) : ℝ) + 1) * π) ∧
    Tendsto (fun k : ℕ ↦ q * (2 * k + 1)) atTop atTop := by
  constructor
  · intro k
    refine ⟨Nat.mul_pos hq (by omega), ?_⟩
    push_cast
    calc
      (q : ℝ) * (2 * k + 1) * ω = (2 * k + 1) * ((q : ℝ) * ω) := by ring
      _ = (2 * k + 1) * ((2 * m + 1) * π) := by rw [hres]
      _ = _ := by ring
  · apply tendsto_atTop_mono (f := fun k : ℕ ↦ k) ?_ tendsto_id
    intro k
    have hqone : 1 ≤ q := hq
    have hmul := Nat.mul_le_mul_right (2 * k + 1) hqone
    change k ≤ q * (2 * k + 1)
    simp only [one_mul] at hmul
    exact (show k ≤ 2 * k + 1 by omega).trans hmul
end UnitaryProducts.PaperProof
