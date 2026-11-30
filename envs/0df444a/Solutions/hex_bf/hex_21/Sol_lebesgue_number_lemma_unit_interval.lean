-- Prove2me | solution 1 for lebesgue_number_lemma_unit_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:04.950848+00:00
-- url     : https://prove2.me/submissions/a4970c92-b400-4643-a25b-8a4fa34b891f

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Theorems.hex_56.hex_ff.Thm_mid_point_Icc
import Theorems.hex_22.hex_c0.Thm_mid_point_I
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
universe u
open scoped unitInterval
theorem _root_.solution {ι : Sort u} {c : ι → Set ℝ}
  (hc₁ : ∀ (i : ι), IsOpen (c i)) (hc₂ : I ⊆ ⋃ (i : ι), c i) :
    ∃ (n : ℕ), (n > 0) ∧ ∀ (i : ℕ) (h : i < n), ∃ (j : ι), Set.Icc ((i : ℝ)/n) ((i+1)/n) ⊆ c j := by
  rcases (lebesgue_number_lemma_of_metric (isCompact_Icc) hc₁ hc₂) with ⟨δ, δ_pos, hδ⟩
  rcases Real.instArchimedean.arch 2 δ_pos with ⟨n, hn⟩

  use n
  have n_pos : 0 < n := by
    by_contra
    have : n = 0 := by linarith
    rw [this] at hn
    have : (2 : ℝ) ≤ 0 := hn
    linarith
  have n_cast_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n_pos

  constructor
  · exact n_pos

  intros i hi
  have mid_point_I : (2 * i + 1 : ℝ)/(2 * n : ℝ) ∈ I := mid_point_I hi
  have mid_point_Icc : (2 * i + 1 : ℝ)/(2 * n : ℝ) ∈ Set.Icc ((i:ℝ)/(n:ℝ)) ((i+1:ℝ)/(n:ℝ)) := mid_point_Icc n_pos
  rcases (hδ ((2 * i + 1 : ℝ)/(2 * n : ℝ)) mid_point_I) with ⟨j, hj⟩
  use j
  apply subset_trans _ hj
  intros x hx
  show dist x ((2 * i + 1 : ℝ)/(2 * n : ℝ)) < δ

  have : 1/(n : ℝ) < δ := by
    apply (div_lt_iff₀ n_cast_pos).mpr
    have hn' : (2 : ℝ) ≤ (n : ℝ) * δ := by simpa [nsmul_eq_mul] using hn
    calc
      1 < 2 := by norm_num
      _ ≤ δ * (n : ℝ) := by simpa [mul_comm] using hn'

  apply lt_of_le_of_lt _ this
  apply le_trans (Real.dist_le_of_mem_Icc hx mid_point_Icc)
  rw [div_sub_div_same]
  simp
