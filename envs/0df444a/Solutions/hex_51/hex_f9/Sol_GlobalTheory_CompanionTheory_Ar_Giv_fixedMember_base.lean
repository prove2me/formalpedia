-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.fixedMember_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:10.480199+00:00
-- url     : https://prove2.me/submissions/f587203b-2dec-40b6-b79a-de3fc95c6fcf

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Theorems.hex_eb.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_epsT_small
import Theorems.hex_6e.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_of_le
import Theorems.hex_7f.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPosPot_of_lt
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv
private theorem isPotential_add' {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (P Q : LocPot X) (hP : IsPotential A P) (hQ : IsPotential A Q) : IsPotential A (P + Q) := by
  refine ⟨fun x j => ?_, fun x x' y hy => ?_⟩
  · show ContDiffOn ℝ _ (fun z => P.φ x ((A.chart j).symm z) + Q.φ x ((A.chart j).symm z))
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (P.U x ∩ Q.U x))
    exact ((hP.1 x j).mono fun z (hz : z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (P.U x ∩ Q.U x)) =>
      ⟨hz.1, hz.2.1⟩).add ((hQ.1 x j).mono fun z
        (hz : z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (P.U x ∩ Q.U x)) => ⟨hz.1, hz.2.2⟩)
  · obtain ⟨⟨hPx, hQx⟩, hPx', hQx'⟩ := hy
    obtain ⟨W1, hW1o, hyW1, G1, hG1, hd1⟩ := hP.2 x x' y ⟨hPx, hPx'⟩
    obtain ⟨W2, hW2o, hyW2, G2, hG2, hd2⟩ := hQ.2 x x' y ⟨hQx, hQx'⟩
    refine ⟨W1 ∩ W2, hW1o.inter hW2o, ⟨hyW1, hyW2⟩, fun z => G1 z + G2 z, fun j => ?_, fun z hz => ?_⟩
    · exact ((hG1 j).mono fun z (hz : z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (W1 ∩ W2)) =>
        ⟨hz.1, hz.2.1⟩).add ((hG2 j).mono fun z
          (hz : z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (W1 ∩ W2)) => ⟨hz.1, hz.2.2⟩)
    · obtain ⟨⟨⟨hz1, hz2⟩, hzPx, hzQx⟩, hzPx', hzQx'⟩ := hz
      have e1 := hd1 z ⟨⟨hz1, hzPx⟩, hzPx'⟩
      have e2 := hd2 z ⟨⟨hz2, hzQx⟩, hzQx'⟩
      show P.φ x z + Q.φ x z - (P.φ x' z + Q.φ x' z) = (G1 z + G2 z).re
      rw [Complex.add_re, ← e1, ← e2]
      ring
end GlobalTheory.CompanionTheory.Ar.Giv
end

set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X) (s : X → X → ℂ) (th : LocPot X) (ph : X → ℝ) (phT : ℝ → X → ℝ) (C₅ C t₀ : ℝ), IsPotential A Θ → IsPosPot A Θ → (∀ y, logNormSec L s y ≤ 0) → IsSingWeight A L s th ph C₅ → IsRegFamily A Θ L s th ph phT C t₀ → ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ ≤ t₀ ∧ ∀ t₁, 0 < t₁ → t₁ ≤ t₂ → IsPotential A (th + LocPot.ofFun (phT t₁) + Θ) ∧ IsPsh A (th + LocPot.ofFun (phT t₁) + Θ + Θ.rsmul (-(1 / 2))) ∧ IsPosPot A (th + LocPot.ofFun (phT t₁) + Θ) ∧ ∀ t, 0 < t → t ≤ t₁ → A.Smooth (fun y => phT t y - phT t₁ y - C * epsT C t₁) ∧ IsPsh A (th + LocPot.ofFun (phT t₁) + Θ + LocPot.ofFun (fun y => phT t y - phT t₁ y - C * epsT C t₁)) ∧ (∀ y, phT t y - phT t₁ y - C * epsT C t₁ ≤ 0) ∧ ∀ y ∉ bdry s, -(|C₅| + |C| + 1) * Real.log (rW L s y) ≤ phT t y - phT t₁ y - C * epsT C t₁ := by
  intro e X _ A Θ L s th ph phT C₅ C t₀ hΘ hpos hlog hSW hRF
  obtain ⟨a, ha, hab⟩ := epsT_small C
  obtain ⟨ht0, -, hR⟩ := hRF
  obtain ⟨hthP, -, -, hSW4⟩ := hSW
  refine ⟨min t₀ a, lt_min ht0 ha, min_le_left _ _, fun t₁ ht₁ ht₁2 => ?_⟩
  have ht₁0 : t₁ ≤ t₀ := ht₁2.trans (min_le_left _ _)
  have ht₁a : t₁ ≤ a := ht₁2.trans (min_le_right _ _)
  obtain ⟨hsm1, hC1, -, -, hpsh1, -, -, -⟩ := hR t₁ ht₁ ht₁0
  obtain ⟨he1, he1'⟩ := hab t₁ ht₁ ht₁a
  have hepsle : epsT C t₁ ≤ 1 / 2 := (le_abs_self _).trans he1
  refine ⟨isPotential_add' A _ _ (isPotential_add' A _ _ hthP (isPotential_ofFun A _ hsm1)) hΘ,
    ?_, ?_, fun t ht htt₁ => ?_⟩
  · exact isPsh_of_le A Θ th (phT t₁) hΘ hpos hthP hsm1 (epsT C t₁) (1 / 2) 0 hepsle hpsh1 _
      (fun x z (hz : z ∈ th.U x ∩ Set.univ ∩ Θ.U x ∩ Θ.U x) => ⟨hz.1.1.1, hz.1.2⟩)
      (fun x z => by
        show th.φ x z + phT t₁ z + Θ.φ x z + -(1 / 2) * Θ.φ x z = th.φ x z + phT t₁ z + 1 / 2 * Θ.φ x z - 0
        ring)
  · exact isPosPot_of_lt A Θ th (phT t₁) hΘ hpos hthP hsm1 (epsT C t₁) 1 (by linarith) hpsh1 _
      (fun x z (hz : z ∈ th.U x ∩ Set.univ ∩ Θ.U x) => ⟨hz.1.1, hz.2⟩)
      (fun x z => by
        show th.φ x z + phT t₁ z + Θ.φ x z = th.φ x z + phT t₁ z + 1 * Θ.φ x z
        ring)
  have htt0 : t ≤ t₀ := htt₁.trans ht₁0
  obtain ⟨hsm, -, hph, -, hpsh, -, -, hmono⟩ := hR t ht htt0
  obtain ⟨he, -⟩ := hab t ht (htt₁.trans ht₁a)
  have hepsle' : epsT C t ≤ 1 := by linarith [le_abs_self (epsT C t)]
  refine ⟨fun j => ((hsm j).sub (hsm1 j)).sub contDiffOn_const, ?_, fun y => ?_, fun y hy => ?_⟩
  · exact isPsh_of_le A Θ th (phT t) hΘ hpos hthP hsm (epsT C t) 1 (C * epsT C t₁) hepsle' hpsh _
      (fun x z (hz : z ∈ th.U x ∩ Set.univ ∩ Θ.U x ∩ Set.univ) => ⟨hz.1.1.1, hz.1.2⟩)
      (fun x z => by
        show th.φ x z + phT t₁ z + Θ.φ x z + (phT t z - phT t₁ z - C * epsT C t₁) =
          th.φ x z + phT t z + 1 * Θ.φ x z - C * epsT C t₁
        ring)
  · have h := hmono t₁ htt₁ ht₁0 y
    linarith
  · have h1 := hph y hy
    have h2 := (hSW4 y hy).1
    have h3 := hC1 y
    have hr : Real.exp 1 ≤ rW L s y := by
      have := hlog y
      unfold rW
      linarith
    have hL : 1 ≤ Real.log (rW L s y) := by
      have h := Real.log_le_log (Real.exp_pos 1) hr
      rwa [Real.log_exp] at h
    have k1 : 0 ≤ (|C₅| - C₅) * Real.log (rW L s y) :=
      mul_nonneg (sub_nonneg.mpr (le_abs_self C₅)) (by linarith)
    have k2 : 0 ≤ (|C| + 1) * (Real.log (rW L s y) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hL)
    have k3 := le_abs_self C
    nlinarith
end GlobalTheory.CompanionTheory.Ar.Giv
