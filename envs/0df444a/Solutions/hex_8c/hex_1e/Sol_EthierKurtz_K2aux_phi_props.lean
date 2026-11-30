-- Prove2me | solution 1 for EthierKurtz.K2aux.phi_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:45:37.277883+00:00
-- url     : https://prove2.me/submissions/6d8ab346-77fd-46e7-8c2c-c2040ba2fc9c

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
import Theorems.hex_f7.hex_63.Thm_EthierKurtz_K2aux_integral_proc_meas
import Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path
import Theorems.hex_37.hex_ff.Thm_EthierKurtz_K2aux_stopped_adapted

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- stopped càdlàg processes are càdlàg -/
lemma stopped_cadlag {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    (hXpath : HasCadlagPaths X) (τ : Ω → WithTop ℝ≥0) :
    HasCadlagPaths (stoppedProcess X τ) := by
  intro w
  cases h : τ w with
  | top =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X s w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X s w
      rw [h, min_top_right]; rfl
    rw [this]
    exact hXpath w
  | coe x =>
    have : (fun s => stoppedProcess X τ s w) = fun s => X (min s x) w := by
      funext s
      show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X (min s x) w
      rw [h, ← WithTop.coe_min]; rfl
    rw [this]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · exact ContinuousWithinAt.comp (f := fun s => min s x) (g := fun u => X u w)
        ((hXpath w).1 (min v x))
        ((Continuous.min continuous_id continuous_const :
          Continuous fun v' : ℝ≥0 => min v' x).continuousWithinAt)
        (fun v' (hv' : v ≤ v') => (min_le_min_right x hv' : min v x ≤ min v' x))
    · by_cases hvx : v ≤ x
      · obtain ⟨a, ha⟩ := (hXpath w).2 v hv
        refine ⟨a, ha.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v' hv'
        show X v' w = X (min v' x) w
        rw [min_eq_left (le_trans (le_of_lt hv') hvx)]
      · push Not at hvx
        refine ⟨X x w, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hvx] with v' hv'
        show X x w = X (min v' x) w
        rw [min_eq_right hv'.1.le]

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

lemma sum_single_eq (Δ : EuclideanSpace ℝ (Fin d)) :
    Δ = ∑ i, Δ i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq]

lemma fderiv_eq_sum (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Δ : EuclideanSpace ℝ (Fin d)) :
    L Δ = ∑ i, Δ i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [sum_single_eq Δ]
  simp [map_sum, map_smul, smul_eq_mul]

lemma fderiv_single_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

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

lemma Gf_eq (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    diffusionMatrixOperator a b f z =
      (1 / 2) * ∑ i, ∑ j, a z i j * pd2 f i j z + ∑ i, b z i * pd f i z := by
  unfold diffusionMatrixOperator pd pd2
  rw [fderiv_eq_sum (fderiv ℝ f z) (b z)]

lemma continuous_pd (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (pd f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_pd2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    Continuous (pd2 f i j) := by
  have e : pd2 f i j = fun z =>
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    funext z; exact fderiv_single_apply f hf z i j
  rw [e]
  have h2 : Continuous (fun z => fderiv ℝ (fderiv ℝ f) z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

lemma continuous_Gf (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (diffusionMatrixOperator a b f) := by
  have e : diffusionMatrixOperator a b f = fun z =>
      (1 / 2) * ∑ i, ∑ j, a z i j * pd2 f i j z + ∑ i, b z i * pd f i z := by
    funext z; exact Gf_eq a b f z
  rw [e]
  refine (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_)).add (continuous_finset_sum _ fun i _ => ?_)
  · exact ((continuous_apply j).comp ((continuous_apply i).comp ha)).mul (continuous_pd2 f hf i j)
  · exact ((PiLp.continuous_apply 2 _ i).comp hb).mul (continuous_pd f hf i)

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

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hXpath : HasCadlagPaths X)
    (θ : Ω → WithTop ℝ≥0) (hθ : IsStoppingTime ℱ θ) (s t : ℝ≥0) (hst : s ≤ t)
    (C0 G : ℝ) (hC0 : ∀ z, |f z| ≤ C0) (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G) :
    Measurable (fun w => f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X θ u.toNNReal w)) ∧
    ∀ w, |f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X θ u.toNNReal w)| ≤ 2 * C0 + ((t : ℝ) - s) * G := by
  have hZad : ∀ u, Measurable[ℱ u] (stoppedProcess X θ u) :=
    stopped_adapted hXad (fun ω u => (hXpath ω).1 u) hθ
  have hZpath : HasCadlagPaths (stoppedProcess X θ) := stopped_cadlag hXpath θ
  have hGc := continuous_Gf a b ha hb f hf
  have hii : ∀ w (a' b' : ℝ), IntervalIntegrable (fun u : ℝ => diffusionMatrixOperator a b f
      (stoppedProcess X θ u.toNNReal w)) volume a' b' :=
    fun w a' b' => intervalIntegrable_path ((hZpath w).1) ((hZpath w).2) hGc a' b'
  have heq : (fun w => ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
      (stoppedProcess X θ u.toNNReal w)) = fun w =>
      (∫ u in (0 : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
        (stoppedProcess X θ u.toNNReal w)) -
      ∫ u in (0 : ℝ)..(s : ℝ), diffusionMatrixOperator a b f (stoppedProcess X θ u.toNNReal w) := by
    funext w; exact (intervalIntegral.integral_interval_sub_left (hii w _ _) (hii w _ _)).symm
  refine ⟨?_, fun w => ?_⟩
  · have h3 : Measurable (fun w => ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
        (stoppedProcess X θ u.toNNReal w)) := by
      rw [heq]
      exact ((integral_proc_meas ℱ _ hZad hZpath _ hGc t).mono (ℱ.le t) le_rfl).sub
        ((integral_proc_meas ℱ _ hZad hZpath _ hGc s).mono (ℱ.le s) le_rfl)
    exact ((hf.continuous.measurable.comp ((hZad t).mono (ℱ.le t) le_rfl)).sub
      (hf.continuous.measurable.comp ((hZad s).mono (ℱ.le s) le_rfl))).sub h3
  · have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ))
      (b := (t : ℝ)) (C := G) (f := fun u : ℝ => diffusionMatrixOperator a b f
        (stoppedProcess X θ u.toNNReal w)) (fun u _ => by rw [Real.norm_eq_abs]; exact hG _)
    have hle : (s : ℝ) ≤ t := by exact_mod_cast hst
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at hint
    have h1 := hC0 (stoppedProcess X θ t w)
    have h2 := hC0 (stoppedProcess X θ s w)
    calc _ ≤ |f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w)| +
          |∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
            (stoppedProcess X θ u.toNNReal w)| := abs_sub _ _
      _ ≤ (|f (stoppedProcess X θ t w)| + |f (stoppedProcess X θ s w)|) +
          |∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
            (stoppedProcess X θ u.toNNReal w)| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by nlinarith

