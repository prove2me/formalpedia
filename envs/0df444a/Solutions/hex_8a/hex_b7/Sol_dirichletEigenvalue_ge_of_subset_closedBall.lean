-- Prove2me | solution 1 for dirichletEigenvalue_ge_of_subset_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:36.528065+00:00
-- url     : https://prove2.me/submissions/8d16089c-ea87-47b9-b05c-8a8e299b65fc

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_65.hex_c6.Thm_dirichletEigenvalue_mono
public import Theorems.hex_7b.hex_c6.Thm_l2NormSq_pos_of_ne_zero
public import Theorems.hex_61.hex_cf.Thm_poincare_inequality_closedBall


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
theorem _root_.solution (Ω : Set ℂ) (c : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hΩ : Ω ⊆ closedBall c ρ) {j : ℕ} (hj : 1 ≤ j) :
    ENNReal.ofReal (1 / (4 * ρ ^ 2)) ≤ dirichletEigenvalue Ω j := by
  refine le_trans ?_ (dirichletEigenvalue_mono Ω hj)
  have hP := poincare_inequality_closedBall Ω c hΩ
  set C : ENNReal := ENNReal.ofReal (4 * ρ ^ 2) with hC
  have hC0 : C ≠ 0 := by
    rw [hC]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCinv : ENNReal.ofReal (1 / (4 * ρ ^ 2)) = C⁻¹ := by
    rw [hC, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
  rw [hCinv]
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
  calc C⁻¹ * l2NormSq u ≤ C⁻¹ * (C * dirichletEnergy u) := by
        gcongr; exact hP u htest
    _ = dirichletEnergy u := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, one_mul]
