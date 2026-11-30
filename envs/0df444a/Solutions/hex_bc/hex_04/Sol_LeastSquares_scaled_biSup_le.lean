-- Prove2me | solution 1 for LeastSquares.scaled_biSup_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:34.68716+00:00
-- url     : https://prove2.me/submissions/a29b401e-f870-4ef8-a7f8-0d06857c7d8f

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_1d.hex_de.Thm_LeastSquares_localizedBall_smul_mem
import Theorems.hex_7a.hex_16.Thm_LeastSquares_abs_smul_of_nonneg
import Theorems.hex_13.hex_cb.Thm_LeastSquares_zero_mem_localizedBall
import Theorems.hex_28.hex_d2.Thm_LeastSquares_localizedBall_mono
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {w : Fin n → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    (hbdd : BddAbove {y | ∃ h ∈ localizedBall H t x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    (δ / t) * (⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) ≤
    ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
  have hr_nonneg : 0 ≤ δ / t := le_of_lt (div_pos hδ ht)

  -- The RHS is always non-negative (supremum of absolute values)
  have hRHS_nonneg : 0 ≤ ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
    apply Real.iSup_nonneg
    intro g
    apply Real.iSup_nonneg
    intro _
    exact abs_nonneg _

  -- If the t-ball is empty, the LHS is 0 ≤ RHS
  by_cases hne_t : (localizedBall H t x).Nonempty
  swap
  · simp only [Set.not_nonempty_iff_eq_empty] at hne_t
    rw [hne_t]
    simp only [Set.mem_empty_iff_false]
    -- ⨆ h, ⨆ (_ : False), f h = ⨆ h, 0 = 0 (since iSup_false gives 0 for ℝ)
    have h_inner_zero : ∀ h : X → ℝ, (⨆ _ : False, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) = 0 := by
      intro h
      simp only [iSup_of_empty']
      exact Real.sSup_empty
    simp only [h_inner_zero, ciSup_const, mul_zero]
    exact hRHS_nonneg

  -- For each h ∈ B_n(t), (δ/t) * |process(h)| = |process((δ/t)•h)| where (δ/t)•h ∈ B_n(δ)
  have h_each_bounded : ∀ h ∈ localizedBall H t x,
      (δ / t) * |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ≤
      ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
    intro h hh
    set g := (δ / t) • h with hg_def
    have hg_mem : g ∈ localizedBall H δ x := localizedBall_smul_mem hH hδ ht hδt hh
    -- (δ/t) * |process(h)| = |process(g)|
    have h_eq : (δ / t) * |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| =
        |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
      rw [← abs_smul_of_nonneg hr_nonneg]
      congr 1
      simp only [hg_def, Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ i, w i * ((δ / t) * h (x i)) = (δ / t) * (w i * h (x i)) := fun i => by ring
      simp only [h1]
      rw [← Finset.mul_sum]
      ring
    rw [h_eq]
    -- Need to show |process(g)| ≤ sup over B_n(δ)
    -- Since g ∈ B_n(δ), this follows from le_ciSup
    have hbdd_δ : BddAbove (Set.range fun (g : X → ℝ) =>
        ⨆ (_ : g ∈ localizedBall H δ x), |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) := by
      obtain ⟨M, hM⟩ := hbdd
      -- First, show M ≥ 0 from the fact that 0 is in the t-ball
      have hM_nonneg : 0 ≤ M := by
        have h0_mem : (0 : X → ℝ) ∈ localizedBall H t x := zero_mem_localizedBall hH ht
        have h0_val : |(n : ℝ)⁻¹ * ∑ i, w i * (0 : X → ℝ) (x i)| = 0 := by
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_zero, abs_zero]
        have h0_in : (0 : ℝ) ∈ {y | ∃ h ∈ localizedBall H t x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|} := by
          exact ⟨0, h0_mem, h0_val.symm⟩
        exact le_trans (le_refl 0) (hM h0_in)
      use M  -- Same bound works since localizedBall δ ⊆ localizedBall t
      intro y hy
      obtain ⟨g', rfl⟩ := hy
      by_cases hg'_mem : g' ∈ localizedBall H δ x
      · simp only [hg'_mem]
        -- g' ∈ B_n(δ) ⊆ B_n(t), so the bound M applies
        have hg'_in_t : g' ∈ localizedBall H t x := localizedBall_mono hδt hg'_mem
        have := hM ⟨g', hg'_in_t, rfl⟩
        -- Need to show ⨆ (_ : True), |...| ≤ M from `this : |...| ≤ M`
        apply ciSup_le
        intro _
        exact this
      · simp only [hg'_mem]
        -- Need to show ⨆ (_ : False), |...| ≤ M. This equals 0 ≤ M
        have h_zero : (⨆ _ : False, |(n : ℝ)⁻¹ * ∑ i, w i * g' (x i)|) = 0 := by
          simp only [iSup_of_empty']
          exact Real.sSup_empty
        rw [h_zero]
        exact hM_nonneg
    apply le_ciSup_of_le hbdd_δ g
    -- Need to show |process(g)| ≤ ⨆ (_ : g ∈ localizedBall H δ x), |process(g)|
    -- Since g ∈ localizedBall H δ x, this is True, and we need x ≤ ⨆ (_ : True), x
    have hbdd_inner : BddAbove (Set.range fun _ : g ∈ localizedBall H δ x =>
        |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) := by
      use |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|
      intro y hy
      obtain ⟨_, rfl⟩ := hy
      exact le_refl _
    exact le_ciSup_of_le hbdd_inner hg_mem (le_refl _)

  -- The biSup ⨆ h ∈ S, f h is the same as ⨆ h, ⨆ (_ : h ∈ S), f h
  -- We use Real.iSup_mul_of_nonneg to distribute multiplication, then ciSup_le

  -- Step 1: Use Real.iSup_mul_of_nonneg to distribute multiplication
  -- Goal: (δ/t) * (⨆ h ∈ B_t, f h) ≤ (⨆ g ∈ B_δ, f g)
  -- After mul_comm: (⨆ h ∈ B_t, f h) * (δ/t) ≤ ...
  -- Use Real.iSup_mul_of_nonneg: (⨆ i, f i) * r = ⨆ i, f i * r
  rw [mul_comm, Real.iSup_mul_of_nonneg hr_nonneg]

  -- Step 2: Apply ciSup_le (need Nonempty)
  haveI : Nonempty (X → ℝ) := ⟨0⟩
  apply ciSup_le
  intro h
  rw [Real.iSup_mul_of_nonneg hr_nonneg]
  -- Handle the inner iSup over the proposition (h ∈ localizedBall H t x)
  by_cases hh : h ∈ localizedBall H t x
  · -- If h ∈ B_n(t), use h_each_bounded
    -- The iSup over (h ∈ B_t) when h ∈ B_t is bounded by the value times h_each_bounded
    have hbdd_inner : BddAbove (Set.range fun _ : h ∈ localizedBall H t x =>
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| * (δ / t)) := by
      use |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| * (δ / t)
      intro y hy
      obtain ⟨_, rfl⟩ := hy
      exact le_refl _
    -- Show iSup ≤ the value at hh
    have h_eq : (⨆ _ : h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| * (δ / t)) =
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| * (δ / t) := by
      apply le_antisymm
      · haveI : Nonempty (h ∈ localizedBall H t x) := ⟨hh⟩
        apply ciSup_le
        intro _
        exact le_refl _
      · exact le_ciSup_of_le hbdd_inner hh (le_refl _)
    rw [h_eq, mul_comm]
    exact h_each_bounded h hh
  · -- If h ∉ B_n(t), the inner iSup is 0 ≤ RHS
    -- Since h ∉ B_n(t), the Prop (h ∈ B_n(t)) is False, so iSup over False = 0
    have h_empty : IsEmpty (h ∈ localizedBall H t x) := by
      rw [isEmpty_Prop]
      exact hh
    have h_zero : (⨆ _ : h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| * (δ / t)) = 0 := by
      simp only [iSup_of_empty']
      exact Real.sSup_empty
    rw [h_zero]
    exact hRHS_nonneg
end LeastSquares
