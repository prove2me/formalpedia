-- Prove2me | solution 1 for exists_linear_ode_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:55.503856+00:00
-- url     : https://prove2.me/submissions/86706867-9afc-4add-84f3-aa22e93adffd

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_20.hex_d2.Thm_hasDerivAt_picardSol
public import Theorems.hex_a2.hex_60.Thm_picardSol_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} {b : ℝ} (hb : 0 ≤ b) (hC : ContinuousOn C (Icc 0 b)) :
    ∃ W : ℝ → 𝔸, W 0 = 1 ∧ ∀ t ∈ Icc 0 b, HasDerivAt W (C t * W t) t := by
  set p : ℝ → ℝ := fun t => max 0 (min b t) with hp
  have hpmem : ∀ t, p t ∈ Icc 0 b := fun t => ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  have hpid : ∀ t ∈ Icc 0 b, p t = t := fun t ht => by
    simp only [hp, min_eq_right ht.2, max_eq_right ht.1]
  set C' : ℝ → 𝔸 := fun t => C (p t) with hC'
  have hC'c : Continuous C' :=
    hC.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hpmem
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hC
  have hM' : ∀ t, ‖C' t‖ ≤ M := fun t => hM _ (hpmem t)
  refine ⟨picardSol C', picardSol_zero hC'c hM', fun t ht => ?_⟩
  have := hasDerivAt_picardSol hC'c hM' t
  simpa [hC', hpid t ht] using this
