-- Prove2me | solution 1 for EthierKurtz.diffusion_stopped_generator_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:03:58.810902+00:00
-- url     : https://prove2.me/submissions/1360cfa3-2aa0-4379-904e-0c64cab4e9a7

import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid
import Theorems.hex_42.hex_31.Thm_EthierKurtz_K2aux_k2s
import Theorems.hex_37.hex_ff.Thm_EthierKurtz_K2aux_stopped_adapted

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section gen
variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [BorelSpace E]

end gen

section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

end incr

section extra
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

end extra

section k2h
variable {d : ℕ}

lemma fderiv_single_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

set_option maxHeartbeats 1000000 in
lemma unif_of_compact {F : Type} [NormedAddCommGroup F] (g : EuclideanSpace ℝ (Fin d) → F)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y ≤ δ → ‖g x - g y‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (hgs.uniformContinuous_of_continuous hg) ε hε
  refine ⟨δ / 2, by positivity, fun x y hxy => ?_⟩
  rw [← dist_eq_norm]; exact (h (by linarith)).le

set_option maxHeartbeats 2000000 in
lemma partial_bdd_unif (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    (∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ (∃ C, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) ∧
    (∃ C, ∀ x, |f x| ≤ C) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y ≤ δ → ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y ≤ δ →
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ ε) := by
  have hc1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hs1 : HasCompactSupport (fderiv ℝ f) := hfc.fderiv (𝕜 := ℝ)
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hs1.fderiv (𝕜 := ℝ)
  have b1 : ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C :=
    Continuous.bounded_above_of_compact_support (E := (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) hc1 hs1
  have b2 : ∃ C, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C :=
    Continuous.bounded_above_of_compact_support (E := (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) hc2 hs2
  have b0 : ∃ C, ∀ x, |f x| ≤ C := by
    obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
    exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  exact ⟨b1, b2, b0, unif_of_compact (F := (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) _ hc1 hs1,
    unif_of_compact (F := (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) _ hc2 hs2⟩

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

end mart

end k2h

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section path
variable {d : ℕ}

end path

section riem
variable {d : ℕ}

end riem

section incr2
variable {d : ℕ}

end incr2

section pmain
variable {d : ℕ}

end pmain

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section martz
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end martz

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2e
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2e

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2f
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2f

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2s
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2s

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section gen
variable {d : ℕ}

lemma gen_continuous' {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (diffusionMatrixOperator a b f) := by
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have heq : diffusionMatrixOperator a b f = fun x => (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ f x (b x) := by
    funext x; unfold diffusionMatrixOperator; simp only [fderiv_single_apply f hf]
  rw [heq]
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (continuous_apply_apply i j).comp ha
    · exact (hc2.clm_apply continuous_const).clm_apply continuous_const
  · have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    exact h1.clm_apply hb

lemma gen_support_subset' {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (diffusionMatrixOperator a b f) ⊆ tsupport f := by
  intro x hx
  by_contra hxs
  apply hx
  have h1 : fderiv ℝ f x = 0 := by
    exact fderiv_of_notMem_tsupport ℝ hxs
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x = 0 := by
    intro j
    have hsub : tsupport (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro y hy
      apply support_fderiv_subset (𝕜 := ℝ)
      intro h0; apply hy; simp [h0]
    exact fderiv_of_notMem_tsupport ℝ (fun h => hxs (hsub h))
  unfold diffusionMatrixOperator
  simp [h1, h2]

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
open scoped ContDiff

set_option maxHeartbeats 4000000 in
theorem solution
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b) (hapos : ∀ x, (a x).PosSemidef)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X B : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (A : ∀ n, ℝ≥0 → Ω n → Matrix (Fin d) (Fin d) ℝ)
    (hXmeas : ∀ n t, Measurable (X n t)) (hBmeas : ∀ n t, Measurable (B n t))
    (hAmeas : ∀ n t i j, Measurable (fun w => A n t w i j))
    (hXpath : ∀ n, HasCadlagPaths (X n)) (hBpath : ∀ n, HasCadlagPaths (B n))
    (hApath : ∀ n i j, HasCadlagPaths (fun t w => A n t w i j))
    (hAsym : ∀ n t w i j, A n t w i j = A n t w j i)
    (hAinc : ∀ n w s t, s < t → (A n t w - A n s w).PosSemidef)
    (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (hℱ : ∀ n t, ℱ n t = ⨆ s : {s : ℝ≥0 // s ≤ t},
      (MeasurableSpace.comap (X n s.val) inferInstance ⊔
        MeasurableSpace.comap (B n s.val) inferInstance ⊔
        ⨆ i : Fin d, ⨆ j : Fin d,
          MeasurableSpace.comap (fun w => A n s.val w i j) inferInstance))
    (hM : ∀ n i, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => X n t w i - B n t w i))
    (hMM : ∀ n i j, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => (X n t w i - B n t w i) * (X n t w j - B n t w j) - A n t w i j))
    (hXjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (X n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hBjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (B n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hAjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j,
      Tendsto (fun n => expectedStoppedMaxJump (P n) (fun t w => A n t w i j) 1 T
        (diffusionExit (X n) r)) atTop (𝓝 0))
    (hBconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (hAconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i j) (fun x => a x i j) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfsupp : tsupport f ⊆ Metric.ball 0 r)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (q : Fin k → ℝ≥0) (hq : ∀ i, q i ≤ s)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun n => ∫ w,
      (f (stoppedProcess (X n) (diffusionExit (X n) r) t w) -
        f (stoppedProcess (X n) (diffusionExit (X n) r) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess (X n) (diffusionExit (X n) r) u.toNNReal w)) *
      ∏ i, h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w) ∂P n)
      atTop (𝓝 0) := by
  classical
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with ht0 | htpos
  · subst ht0
    have hs0 : s = 0 := le_antisymm hst bot_le
    subst hs0
    simp
  have hXad : ∀ n t, Measurable[ℱ n t] (X n t) := by
    intro n t
    rw [measurable_iff_comap_le, hℱ n t]
    exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t}) (le_sup_left.trans le_sup_left)
  have hBad : ∀ n t, Measurable[ℱ n t] (B n t) := by
    intro n t
    rw [measurable_iff_comap_le, hℱ n t]
    exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t}) (le_sup_right.trans le_sup_left)
  have hAad : ∀ n t i j, Measurable[ℱ n t] (fun w => A n t w i j) := by
    intro n t i j
    rw [measurable_iff_comap_le, hℱ n t]
    exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t})
      (le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le j le_rfl)))
  have hτST : ∀ n, IsStoppingTime (ℱ n) (diffusionExit (X n) r) := fun n =>
    diffusionExit_isStoppingTime (ℱ n) (X n) (hXad n) (hXpath n) r
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by first | exact WithTop.coe_le_coe.2 le_top | simp | norm_cast)
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset
      (isClosed_tsupport f) (hfsupp.trans Metric.ball_subset_closedBall)
  obtain ⟨⟨C1, hC1⟩, ⟨C2, hC2⟩, ⟨C0, hC0⟩, hmod1, hmod2⟩ := partial_bdd_unif f hf2 hfc
  obtain ⟨G, hG'⟩ := (gen_continuous' ha hb hf2).bounded_above_of_compact_support
    (hfc.mono' (gen_support_subset' (a := a) (b := b) f))
  have hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G := fun z => by
    rw [← Real.norm_eq_abs]; exact hG' z
  obtain ⟨ρ, hρr, hρsub⟩ := exists_lt_subset_ball (isClosed_tsupport f) hfsupp
  have hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0 := fun z hz => by
    by_contra hne
    have h1 := hρsub (gen_support_subset' (a := a) (b := b) f hne)
    rw [mem_ball_zero_iff] at h1
    linarith
  obtain ⟨Cb', hCb'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
    hb.continuousOn
  have hgA : Continuous (fun x => ∑ i, ∑ j, |a x i j|) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_abs.comp ((continuous_apply_apply i j).comp ha)
  obtain ⟨Ca', hCa'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
    hgA.continuousOn
  set Cb := max Cb' 0 with hCbdef
  set Ca := max Ca' 0 with hCadef
  have hCbp : 0 ≤ Cb := le_max_right _ _
  have hCap : 0 ≤ Ca := le_max_right _ _
  have hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb := fun z hz =>
    (hCb' z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
  have hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca := fun z hz i j => by
    have h1 := hCa' z (mem_closedBall_zero_iff.2 hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
    have h2 : |a z i j| ≤ ∑ i, ∑ j, |a z i j| :=
      (Finset.single_le_sum (f := fun j => |a z i j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |a z i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
    exact h2.trans (h1.trans (le_max_left _ _))
  have hC0p : 0 ≤ C0 := (abs_nonneg _).trans (hC0 0)
  have hC2p : 0 ≤ C2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hC2 0)
  have hGp : 0 ≤ G := (norm_nonneg _).trans (hG' 0)
  set T : ℝ := (t : ℝ) - s with hTdef
  have hT0 : 0 ≤ T := sub_nonneg.2 (by exact_mod_cast hst)
  set CH : ℝ := ∏ i, ‖h i‖ with hCHdef
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hCH : ∀ n w, |∏ i, h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w)| ≤ CH :=
    fun n w => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _)
        (fun i _ => by rw [← Real.norm_eq_abs]; exact (h i).norm_coe_le_norm _)
  have hH : ∀ n, StronglyMeasurable[ℱ n s]
      (fun w => ∏ i, h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w)) := by
    intro n
    have hi : ∀ i, StronglyMeasurable[ℱ n s]
        (fun w => h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w)) := fun i =>
      ((h i).continuous.measurable.comp ((stopped_adapted (hXad n)
        (fun w0 u => (hXpath n w0).1 u) (hτST n) (q i)).mono ((ℱ n).mono (hq i)) le_rfl)).stronglyMeasurable
    have := Finset.stronglyMeasurable_prod
      (f := fun i w => h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w)) Finset.univ
      (fun i _ => hi i)
    convert this using 1
    funext w
    simp [Finset.prod_apply]
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set η' : ℝ := η / (2 * (CH + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hCHη : CH * η' < η := by
    rw [hη'def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  set K : ℝ := T * (d * Cb + d ^ 2 * Ca) + C2 * d ^ 2 * Cb * T + 2 * d * Ca * T with hKdef
  have hK0 : 0 ≤ K := by positivity
  set η1 : ℝ := min 1 (η' / (4 * (K + 1))) with hη1def
  have hη1 : 0 < η1 := lt_min one_pos (by positivity)
  have hη1K : η1 * K ≤ η' / 4 := by
    have h1 : η1 ≤ η' / (4 * (K + 1)) := min_le_right _ _
    calc η1 * K ≤ η' / (4 * (K + 1)) * (K + 1) :=
          mul_le_mul h1 (by linarith) hK0 (by positivity)
      _ = η' / 4 := by field_simp
  obtain ⟨δ1, hδ1, hδ1m⟩ := hmod1 η1 hη1
  obtain ⟨δ2, hδ2, hδ2m⟩ := hmod2 η1 hη1
  set ε : ℝ := min η1 (min δ1 (δ2 / 2)) with hεdef
  have hε : 0 < ε := lt_min hη1 (lt_min hδ1 (by positivity))
  have hεη : ε ≤ η1 := min_le_left _ _
  have hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ η1 := fun z z' hz =>
    hδ1m z z' (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ η1 := fun z z' hz => by
    refine hδ2m z z' (hz.trans ?_)
    have : ε ≤ δ2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  set c : ℝ := T * G + 2 * (2 * C0 + T * G) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set ηp : ℝ := η' / (4 * (c + 1)) with hηpdef
  have hηp : 0 < ηp := by positivity
  have hcηp : c * ηp ≤ η' / 4 := by
    rw [hηpdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δ, hδ, hK1ev⟩ := diffusion_stopped_modulus a b ha hb hapos P X B A hXmeas hBmeas hAmeas
    hXpath hBpath hApath hAsym hAinc ℱ hℱ hM hMM hXjump hBjump hAjump hBconv hAconv r hr t
    (ε / 2) ηp (by positivity) hηp
  -- choose N
  set E00 : ℝ := T * (d * η1 * Cb + d ^ 2 * Ca * η1) + C2 * d ^ 2 * ε * Cb * T + 2 * η1 * d * Ca * T
    with hE00def
  have hE00 : E00 ≤ η' / 4 := by
    have h1 : C2 * d ^ 2 * ε * Cb * T ≤ C2 * d ^ 2 * η1 * Cb * T := by
      have : 0 ≤ C2 * d ^ 2 := by positivity
      have h2 : C2 * d ^ 2 * ε ≤ C2 * d ^ 2 * η1 := mul_le_mul_of_nonneg_left hεη this
      have h3 : 0 ≤ Cb * T := by positivity
      nlinarith
    have h4 : E00 ≤ η1 * K := by
      rw [hE00def, hKdef]; nlinarith
    linarith
  set c' : ℝ := C2 * (d + 1) * d ^ 2 * Cb ^ 2 * T ^ 2 + 4 * d * η1 * Cb ^ 2 * T ^ 2 with hc'def
  have hN0eq : ∀ N : ℕ, k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N 0 0 0 0 0 0 =
      E00 + c' * (1 / (N : ℝ)) := fun N => by
    rw [hE00def, hc'def]; unfold k2err k2base; ring
  have hNlim : Tendsto (fun N : ℕ => k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N 0 0 0 0 0 0)
      atTop (𝓝 E00) := by
    simp only [hN0eq]
    have := (tendsto_const_nhds (x := E00)).add
      ((tendsto_const_nhds (x := c')).mul tendsto_one_div_atTop_nhds_zero_nat)
    simpa using this
  have hTN : Tendsto (fun N : ℕ => T * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T)).mul tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((hNlim.eventually (gt_mem_nhds (show E00 < E00 + η' / 4 by
    linarith))).and (hTN.eventually (ge_mem_nhds hδ))).and (eventually_ge_atTop 1) |>.exists
  have hN : 0 < N := hN3
  have hTNδ : T / N ≤ δ := by rw [div_eq_mul_one_div]; exact hN2
  -- choose ι
  have hgc : Continuous (fun ι : ℝ => k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N ι 0 0 0 0 0) := by
    unfold k2err k2base; simp only [zero_div, mul_zero, add_zero]; fun_prop
  obtain ⟨δι, hδι, hδιm⟩ := Metric.eventually_nhds_iff.1 ((hgc.tendsto 0).eventually
    (gt_mem_nhds hN1))
  set ι : ℝ := min (δι / 2) (1 / 2) with hιdef
  have hι : 0 < ι := lt_min (by positivity) (by norm_num)
  have hι2 : ι ≤ 1 / 2 := min_le_right _ _
  have hgι : k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N ι 0 0 0 0 0 < E00 + η' / 4 := by
    refine hδιm ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hι]
    exact (min_le_left _ _).trans_lt (by linarith)
  -- limits in n
  have hΦc : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N ι p.1 p.2.1 p.2.2.1 p.2.2.2 0) := by
    unfold k2err k2base; fun_prop
  have hreal : ∀ {u : ℕ → ℝ≥0∞}, Tendsto u atTop (𝓝 0) →
      Tendsto (fun n => (u n).toReal) atTop (𝓝 0) := fun hu => by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
    rw [ENNReal.toReal_zero] at h1
    exact h1
  have hjX := hreal (hXjump r hr t htpos)
  have hjB := hreal (hBjump r hr t htpos)
  have hjA : Tendsto (fun n => ∑ i, ∑ j, (expectedStoppedMaxJump (P n) (fun t w => A n t w i j) 1 t
      (diffusionExit (X n) r)).toReal) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ => hreal (hAjump r hr t htpos i j)
  have hpd : Tendsto (fun n => ∑ i, (P n {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) t (diffusionExit (X n) r) w}).toReal +
      ∑ i, ∑ j, (P n {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i j) (fun x => a x i j) t (diffusionExit (X n) r) w}).toReal)
      atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      hreal (hBconv r hr t htpos i ι hι)
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
        hreal (hAconv r hr t htpos i j ι hι)
    simpa using h1.add h2
  have hseq := (hΦc.tendsto _).comp (hjX.prodMk_nhds (hjB.prodMk_nhds (hjA.prodMk_nhds hpd)))
  have hev1 := hseq.eventually (gt_mem_nhds (show k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N ι
    (0, (0 : ℝ), (0 : ℝ), (0 : ℝ)).1 (0, (0 : ℝ), (0 : ℝ), (0 : ℝ)).2.1
    (0, (0 : ℝ), (0 : ℝ), (0 : ℝ)).2.2.1 (0, (0 : ℝ), (0 : ℝ), (0 : ℝ)).2.2.2 0 <
      E00 + η' / 4 + η' / 4 by dsimp only; linarith))
  have hfin : ∀ {u : ℕ → ℝ≥0∞}, Tendsto u atTop (𝓝 0) → ∀ᶠ n in atTop, u n ≠ (⊤ : ℝ≥0∞) := fun hu =>
    (hu.eventually (gt_mem_nhds one_pos)).mono fun n hn => ne_top_of_lt hn
  filter_upwards [hev1, hK1ev, hfin (hXjump r hr t htpos), hfin (hBjump r hr t htpos),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      hfin (hAjump r hr t htpos i j)] with n hn1 hn2 hn3 hn4 hn5
  have hk := k2s a b ha hb (P n) (X n) (B n) (A n) (ℱ n) (hXad n) (hBad n) (hAad n) (hXpath n)
    (hBpath n) (hApath n) (hM n) (hMM n) r hr f hf2 ρ hρr hvan C0 C1 C2 Cb Ca G hC0 hC1 hC2 hCb
    hCa hG ε η1 η1 hε hω1 hω2 hCbp hCap hη1.le s t hst N hN ι hι hι2 _ (hH n) CH (hCH n) hn3 hn4
    hn5
  set po : ℝ := (P n {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) u w -
            stoppedProcess (X n) (diffusionExit (X n) r) v w‖}).toReal with hpodef
  have hpo : po ≤ ηp := by
    refine ENNReal.toReal_le_of_le_ofReal hηp.le ((measure_mono ?_).trans hn2)
    rintro w ⟨u, v, hu, hv, huv, hw⟩
    exact ⟨u, v, hu, hv, huv.trans hTNδ, hw⟩
  have hpo0 : 0 ≤ po := ENNReal.toReal_nonneg
  dsimp only [Function.comp_apply] at hn1
  have hsplit : ∀ x1 x2 x3 x4 : ℝ, k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N ι x1 x2 x3 x4 po =
      k2err d C0 C1 C2 Cb Ca G η1 η1 ε r ρ T N ι x1 x2 x3 x4 0 + c * po := fun x1 x2 x3 x4 => by
    unfold k2err; rw [hcdef]; ring
  rw [hsplit] at hk
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (hk.trans (mul_le_mul_of_nonneg_left ?_ hCH0)) hCHη
  have : c * po ≤ c * ηp := mul_le_mul_of_nonneg_left hpo hc0
  linarith

