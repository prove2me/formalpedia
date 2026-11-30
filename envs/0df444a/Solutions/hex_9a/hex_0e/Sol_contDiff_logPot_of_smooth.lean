-- Prove2me | solution 1 for contDiff_logPot_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:57.931526+00:00
-- url     : https://prove2.me/submissions/ea668b86-38ce-4839-baba-9ac879ee4235

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3a.hex_6b.Thm_BddSupp_contDiff_logPot
public import Theorems.hex_43.hex_da.Thm_bddSupp_of_continuous
public import Theorems.hex_81.hex_d7.Thm_hasCompactSupport_dirDeriv
public import Theorems.hex_08.hex_d1.Thm_hasFDerivAt_logPot_of_C1

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    ContDiff ℝ (⊤ : ℕ∞) (logPot h) := by
  have key : ∀ n : ℕ, ∀ g : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ContDiff ℝ n (logPot g) := by
    intro n
    induction n with
    | zero =>
      intro g hg hgc
      obtain ⟨M, ρ, hb⟩ := bddSupp_of_continuous hg.continuous hgc
      exact contDiff_zero.2 hb.contDiff_logPot.continuous
    | succ n ih =>
      intro g hg hgc
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_hasFDerivAt]
      refine ⟨fun w => logPot (dirDeriv g 1) w • Complex.reCLM +
        logPot (dirDeriv g Complex.I) w • Complex.imCLM, ?_, fun w =>
        hasFDerivAt_logPot_of_C1 hg1 hgc w⟩
      have hdg : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (dirDeriv g v) := fun v =>
        (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      refine ContDiff.add ?_ ?_
      · exact (ih _ (hdg 1) (hasCompactSupport_dirDeriv hgc 1)).smul contDiff_const
      · exact (ih _ (hdg Complex.I) (hasCompactSupport_dirDeriv hgc Complex.I)).smul
          contDiff_const
  exact contDiff_infty.2 fun n => key n h hh hc
