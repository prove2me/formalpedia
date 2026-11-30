-- Prove2me | solution 1 for EthierKurtz.K2aux.mart_qv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:32:27.2353+00:00
-- url     : https://prove2.me/submissions/e54b98da-d950-4a88-97cb-b8423b31ef31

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

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma martingale_indicator {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {F : Set Ω} (hF : MeasurableSet[ℱ 0] F) :
    Martingale (fun t => F.indicator (N t)) ℱ P := by
  refine ⟨fun t => (hN.1 t).indicator (ℱ.mono zero_le _ hF), fun i j hij => ?_⟩
  refine (condExp_indicator (hN.integrable j) (ℱ.mono zero_le _ hF)).trans ?_
  filter_upwards [hN.2 i j hij] with ω h
  simp only [Set.indicator]
  split_ifs <;> simp [h]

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

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

lemma integral_mul_incr_eq_zero {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {u v : ℝ≥0}
    (huv : u ≤ v) {η : Ω → ℝ} (hη : StronglyMeasurable[ℱ u] η)
    (hint : ∀ t, Integrable (fun w => η w * N t w) P) :
    ∫ w, η w * (N v w - N u w) ∂P = 0 := by
  have key : ∫ w, η w * N v w ∂P = ∫ w, η w * N u w ∂P := by
    calc ∫ w, η w * N v w ∂P = ∫ w, (P[η * N v | ℱ u]) w ∂P :=
          (integral_condExp (ℱ.le u)).symm
      _ = ∫ w, η w * N u w ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hη (hint v) (hN.integrable v),
          hN.2 u v huv] with w h1 h2
        rw [h1]; simp [h2]
  simp_rw [mul_sub]
  rw [integral_sub (hint v) (hint u), key, sub_self]

lemma martingale_incr_orth {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {u v : ℝ≥0}
    (huv : u ≤ v) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ u] ξ) {C : ℝ} (hC : ∀ w, |ξ w| ≤ C) :
    ∫ w, ξ w * (N v w - N u w) ∂P = 0 :=
  integral_mul_incr_eq_zero hN huv hξ fun t => (hN.integrable t).bdd_mul
    (hξ.mono (ℱ.le u)).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC w)

lemma martingale_incr_mul {N₁ N₂ Q : ℝ≥0 → Ω → ℝ} (h1 : Martingale N₁ ℱ P)
    (h2 : Martingale N₂ ℱ P)
    (h12 : Martingale (fun t w => N₁ t w * N₂ t w - Q t w) ℱ P)
    (hL1 : ∀ t, MemLp (N₁ t) 2 P) (hL2 : ∀ t, MemLp (N₂ t) 2 P) {u v : ℝ≥0} (huv : u ≤ v)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ u] ξ) {C : ℝ} (hC : ∀ w, |ξ w| ≤ C) :
    ∫ w, ξ w * ((N₁ v w - N₁ u w) * (N₂ v w - N₂ u w)) ∂P =
      ∫ w, ξ w * (Q v w - Q u w) ∂P := by
  have hξm : AEStronglyMeasurable ξ P := (hξ.mono (ℱ.le u)).aestronglyMeasurable
  have hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ C :=
    Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC w
  have hprod : ∀ s t, Integrable (fun w => N₁ s w * N₂ t w) P := fun s t =>
    (hL1 s).integrable_mul (hL2 t)
  have hbdd : ∀ {g : Ω → ℝ}, Integrable g P → Integrable (fun w => ξ w * g w) P :=
    fun hg => hg.bdd_mul hξm hξb
  -- Y-part
  have hY := martingale_incr_orth h12 huv hξ hC
  -- cross parts
  have hA : ∫ w, (ξ w * N₁ u w) * (N₂ v w - N₂ u w) ∂P = 0 := by
    refine integral_mul_incr_eq_zero h2 huv (hξ.mul (h1.1 u)) fun t => ?_
    have := hbdd (hprod u t)
    refine this.congr (Eventually.of_forall fun w => ?_)
    try simp only
    ring
  have hB : ∫ w, (ξ w * N₂ u w) * (N₁ v w - N₁ u w) ∂P = 0 := by
    refine integral_mul_incr_eq_zero h1 huv (hξ.mul (h2.1 u)) fun t => ?_
    have := hbdd (hprod t u)
    refine this.congr (Eventually.of_forall fun w => ?_)
    try simp only
    ring
  have hQint : ∀ t, Integrable (Q t) P := fun t => by
    have := (hprod t t).sub (h12.integrable t)
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp
  have e : ∀ w, ξ w * ((N₁ v w - N₁ u w) * (N₂ v w - N₂ u w)) =
      ξ w * ((N₁ v w * N₂ v w - Q v w) - (N₁ u w * N₂ u w - Q u w)) +
      ξ w * (Q v w - Q u w) - (ξ w * N₁ u w) * (N₂ v w - N₂ u w) -
      (ξ w * N₂ u w) * (N₁ v w - N₁ u w) := fun w => by ring
  simp_rw [e]
  have i1 : Integrable (fun w => ξ w * ((N₁ v w * N₂ v w - Q v w) -
      (N₁ u w * N₂ u w - Q u w))) P :=
    hbdd ((h12.integrable v).sub (h12.integrable u))
  have i2 : Integrable (fun w => ξ w * (Q v w - Q u w)) P := hbdd ((hQint v).sub (hQint u))
  have i3 : Integrable (fun w => (ξ w * N₁ u w) * (N₂ v w - N₂ u w)) P := by
    have := hbdd ((hprod u v).sub (hprod u u))
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; ring
  have i4 : Integrable (fun w => (ξ w * N₂ u w) * (N₁ v w - N₁ u w)) P := by
    have := hbdd ((hprod v u).sub (hprod u u))
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; ring
  have i12 : Integrable (fun w => ξ w * ((N₁ v w * N₂ v w - Q v w) -
      (N₁ u w * N₂ u w - Q u w)) + ξ w * (Q v w - Q u w)) P := i1.add i2
  have i123 : Integrable (fun w => ξ w * ((N₁ v w * N₂ v w - Q v w) -
      (N₁ u w * N₂ u w - Q u w)) + ξ w * (Q v w - Q u w) -
      (ξ w * N₁ u w) * (N₂ v w - N₂ u w)) P := i12.sub i3
  rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2, hA, hB, hY]
  ring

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

lemma mart_setup (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (Mh : Fin d → ℝ≥0 → Ω → ℝ) (Ah : Fin d → Fin d → ℝ≥0 → Ω → ℝ) (F : Set Ω)
    (hF : MeasurableSet[ℱ 0] F)
    (hMm : ∀ i, Martingale (Mh i) ℱ P)
    (hYm : ∀ i j, Martingale (fun u w => Mh i u w * Mh j u w - Ah i j u w) ℱ P)
    (hAint : ∀ i j u, Integrable (F.indicator (Ah i j u)) P) :
    (∀ i, Martingale (fun u w => F.indicator (Mh i u) w) ℱ P) ∧
    (∀ i j, Martingale (fun u w => F.indicator (Mh i u) w * F.indicator (Mh j u) w -
      F.indicator (Ah i j u) w) ℱ P) ∧
    (∀ i u, MemLp (fun w => F.indicator (Mh i u) w) 2 P) := by
  have h1 : ∀ i, Martingale (fun u w => F.indicator (Mh i u) w) ℱ P := fun i =>
    martingale_indicator (hMm i) hF
  have heq : ∀ i j, (fun u w => F.indicator (Mh i u) w * F.indicator (Mh j u) w -
      F.indicator (Ah i j u) w) = fun u => F.indicator ((fun u w => Mh i u w * Mh j u w -
        Ah i j u w) u) := by
    intro i j; funext u w
    by_cases hw : w ∈ F
    · simp [Set.indicator_of_mem hw]
    · simp [Set.indicator_of_notMem hw]
  have h2 : ∀ i j, Martingale (fun u w => F.indicator (Mh i u) w * F.indicator (Mh j u) w -
      F.indicator (Ah i j u) w) ℱ P := by
    intro i j; rw [heq i j]; exact martingale_indicator (hYm i j) hF
  refine ⟨h1, h2, fun i u => ?_⟩
  have hm : AEStronglyMeasurable (fun w => F.indicator (Mh i u) w) P :=
    (((h1 i).1 u).mono (ℱ.le u)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have : (fun w => F.indicator (Mh i u) w ^ 2) = fun w =>
      (F.indicator (Mh i u) w * F.indicator (Mh i u) w - F.indicator (Ah i i u) w) +
        F.indicator (Ah i i u) w := by
    funext w; ring
  rw [this]
  exact ((h2 i i).integrable u).add (hAint i i u)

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
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (Mh : Fin d → ℝ≥0 → Ω → ℝ) (Ah : Fin d → Fin d → ℝ≥0 → Ω → ℝ) (F : Set Ω)
    (hF : MeasurableSet[ℱ 0] F)
    (hMF : ∀ i u w, w ∉ F → Mh i u w = Mh i 0 w)
    (hAF : ∀ i j u w, w ∉ F → Ah i j u w = Ah i j 0 w)
    (hMm : ∀ i, Martingale (Mh i) ℱ P)
    (hYm : ∀ i j, Martingale (fun u w => Mh i u w * Mh j u w - Ah i j u w) ℱ P)
    (hAint : ∀ i j u, Integrable (F.indicator (Ah i j u)) P) (i : Fin d) {u v : ℝ≥0}
    (huv : u ≤ v) :
    Integrable (fun w => (Mh i v w - Mh i u w) ^ 2) P ∧
    ∫ w, (Mh i v w - Mh i u w) ^ 2 ∂P = ∫ w, (Ah i i v w - Ah i i u w) ∂P ∧
    Integrable (fun w => Ah i i v w - Ah i i u w) P := by
  obtain ⟨h1, h2, hL2⟩ := mart_setup P ℱ Mh Ah F hF hMm hYm hAint
  have hdM : ∀ w, Mh i v w - Mh i u w = F.indicator (Mh i v) w - F.indicator (Mh i u) w := by
    intro w
    by_cases hw : w ∈ F
    · simp [Set.indicator_of_mem hw]
    · simp only [Set.indicator_of_notMem hw, sub_zero]
      rw [hMF i v w hw, hMF i u w hw, sub_self]
  have hdA : ∀ w, Ah i i v w - Ah i i u w =
      F.indicator (Ah i i v) w - F.indicator (Ah i i u) w := by
    intro w
    by_cases hw : w ∈ F
    · simp [Set.indicator_of_mem hw]
    · simp only [Set.indicator_of_notMem hw, sub_zero]
      rw [hAF i i v w hw, hAF i i u w hw, sub_self]
  simp only [hdM, hdA]
  refine ⟨?_, ?_, (hAint i i v).sub (hAint i i u)⟩
  · simp only [sq]; exact ((hL2 i v).sub (hL2 i u)).integrable_mul ((hL2 i v).sub (hL2 i u))
  · have := martingale_incr_mul (h1 i) (h1 i) (h2 i i) (hL2 i) (hL2 i) huv
      (ξ := fun _ => (1 : ℝ)) stronglyMeasurable_const (C := 1) (fun _ => by simp)
    simpa [sq] using this

