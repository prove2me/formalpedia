-- Prove2me | solution 1 for dirichletEigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:59.640468+00:00
-- url     : https://prove2.me/submissions/f529b158-a0d3-4c2f-a37b-79d992778f61

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_65.hex_c6.Thm_dirichletEigenvalue_mono
public import Theorems.hex_7f.hex_f2.Thm_poincare_inequality
public import Theorems.hex_7b.hex_c6.Thm_l2NormSq_pos_of_ne_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution (Ω : Set ℂ) (hb : Bornology.IsBounded Ω) {j : ℕ}
    (hj : 1 ≤ j) : 0 < dirichletEigenvalue Ω j := by
  refine lt_of_lt_of_le ?_ (dirichletEigenvalue_mono Ω hj)
  obtain ⟨C, hC, hP⟩ := poincare_inequality Ω hb
  have key : (C : ENNReal)⁻¹ ≤ dirichletEigenvalue Ω 1 := by
    unfold dirichletEigenvalue
    refine le_iInf fun V => le_iInf fun hV => le_iInf fun hdim => ?_
    obtain ⟨⟨u, huV⟩, hu0⟩ : ∃ x : V, x ≠ 0 := by
      have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
      exact exists_ne 0
    have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
    refine le_iSup_of_le u (le_iSup_of_le huV (le_iSup_of_le hu0' ?_))
    have htest := hV huV
    have hl2pos := l2NormSq_pos_of_ne_zero htest.1.continuous hu0'
    have hl2fin : l2NormSq u ≠ ⊤ := by
      unfold l2NormSq
      have h2 : MemLp u 2 volume := htest.1.continuous.memLp_of_hasCompactSupport htest.2.1
      have := h2.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
      simpa using this.ne
    unfold rayleigh
    rw [ENNReal.le_div_iff_mul_le (Or.inl hl2pos.ne') (Or.inl hl2fin)]
    calc (C : ENNReal)⁻¹ * l2NormSq u ≤ (C : ENNReal)⁻¹ * (C * dirichletEnergy u) := by
          gcongr; exact hP u htest
      _ = dirichletEnergy u := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hC.ne') ENNReal.coe_ne_top,
            one_mul]
  exact lt_of_lt_of_le (ENNReal.inv_pos.2 ENNReal.coe_ne_top) key
