-- Prove2me | solution 1 for UnitaryProducts.Paper.midpoint_error_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:26.374158+00:00
-- url     : https://prove2.me/submissions/e78ffa84-2b43-4e51-8ca2-48330c1c86d0

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_60.hex_0e.Thm_UnitaryProducts_Paper_piecewise_product_error_le_integral
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x)
    (n : ℕ) (t : ℕ → ℝ) (ht : (variationCheckpoints H T n).2.1 t) :
    ‖midpointProduct ((levelFunctionData F).2 H) n t - U T‖ ≤
      (∑ j ∈ Finset.range n, ∫ x in t j..t (j + 1),
        ‖H x - H ((t j + t (j + 1)) / 2)‖) +
      T * ⨆ j : Fin n, ‖H ((t j + t (j + 1)) / 2) -
        (levelFunctionData F).1 (H ((t j + t (j + 1)) / 2))‖ := by
  have hmid : ∀ j < n, (t j + t (j + 1)) / 2 ∈ Icc 0 T := fun j hj ↦
    ⟨by linarith [ht.2.1 ▸ ht.1 (Nat.zero_le j), ht.1 (Nat.le_succ j)],
      by linarith [ht.2.2 ▸ ht.1 hj, ht.1 (Nat.le_succ j)]⟩
  let G := fun j ↦ scalarEntryMap F (H ((t j + t (j + 1)) / 2))
  have hb := piecewise_product_error_le_integral hT hreg hU n t ht G
    (fun j hj ↦ scalarEntryMap_isHermitian F hodd (hH _ (hmid j hj)))
  let β := ⨆ i : Fin n, ‖H ((t i + t (i + 1)) / 2) -
    (levelFunctionData F).1 (H ((t i + t (i + 1)) / 2))‖
  have hβ : ∀ j < n, ‖H ((t j + t (j + 1)) / 2) - G j‖ ≤ β := fun j hj ↦
    le_ciSup (f := fun i : Fin n ↦ ‖H ((t i + t (i + 1)) / 2) -
      (levelFunctionData F).1 (H ((t i + t (i + 1)) / 2))‖)
      (Set.finite_range _).bddAbove ⟨j, hj⟩
  have hi : ∀ j < n, ∀ c : 𝕄,
      IntervalIntegrable (fun x ↦ ‖H x - c‖) volume (t j) (t (j + 1)) := fun j hj c ↦
    (((hreg.intervalIntegrable_on hT.le).mono_set (by
      rw [uIcc_of_le (ht.1 (Nat.le_succ j)), uIcc_of_le hT.le]
      exact Icc_subset_Icc (ht.2.1 ▸ ht.1 (Nat.zero_le j))
        (ht.2.2 ▸ ht.1 hj))).sub intervalIntegrable_const).norm
  have hsum : ∑ j ∈ Finset.range n, ∫ _x in t j..t (j + 1), β = T * β := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, ← Finset.sum_mul,
      Finset.sum_range_sub, ht.2.1, ht.2.2, sub_zero]
  refine hb.trans ?_
  change _ ≤ _ + T * β
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [← intervalIntegral.integral_add (hi j hj' _) intervalIntegrable_const]
  exact intervalIntegral.integral_mono_on (ht.1 (Nat.le_succ j)) (hi j hj' _)
    ((hi j hj' _).add intervalIntegrable_const) fun x _ ↦
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl (hβ j hj'))
end UnitaryProducts.Paper
