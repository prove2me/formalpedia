-- Prove2me | solution 1 for BenchmarkTracking.Verification.theorem_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:46:02.734163+00:00
-- url     : https://prove2.me/submissions/62934936-e897-473b-9a6d-ea3fad36b130
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Theorems.hex_1a.hex_d9.Thm_BenchmarkTracking_Verification_lemma_3_2
import Theorems.hex_e8.hex_d5.Thm_BenchmarkTracking_Verification_prop_3_5_existence
import Theorems.hex_e8.hex_9f.Thm_BenchmarkTracking_Verification_prop_3_5_representation
import Theorems.hex_62.hex_ff.Thm_BenchmarkTracking_Verification_remark_3_6
import Theorems.hex_00.hex_ad.Thm_BenchmarkTracking_Verification_psi_bounded
import Theorems.hex_0c.hex_dd.Thm_BenchmarkTracking_Verification_eq_3_9_lr_add_lrr_pos
import Theorems.hex_6a.hex_3c.Thm_BenchmarkTracking_Verification_dual_change_of_variables

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

private theorem dwc {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (h : ∀ t ∈ s, f t = g t) (hx : x ∈ s) :
    derivWithin f s x = derivWithin g s x := derivWithin_congr h (h x hx)

private theorem pd_congr2 (l l' : ℝ → ℝ → ℝ)
    (h : ∀ r z, 0 ≤ r → 0 ≤ z → l r z = l' r z) (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    pd2₁ l (Ici 0) r z = pd2₁ l' (Ici 0) r z ∧
      pd2₁ (pd2₁ l (Ici 0)) (Ici 0) r z = pd2₁ (pd2₁ l' (Ici 0)) (Ici 0) r z := by
  have e1 : ∀ r, 0 ≤ r → pd2₁ l (Ici 0) r z = pd2₁ l' (Ici 0) r z :=
    fun r hr => dwc (fun a ha => h a z ha hz) hr
  exact ⟨e1 r hr, dwc (fun a ha => e1 a ha) hr⟩

private theorem dual_congr {d : ℕ} (M : Params d) (hβ : 0 < M.beta) (ρ : ℝ)
    (u u' : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ y h z, y ∈ Ioc 0 M.beta → 0 ≤ h → 0 ≤ z → u y h z = u' y h z)
    (hu : IsClassicalSolDual M ρ u) : IsClassicalSolDual M ρ u' := by
  obtain ⟨hc, hpde, hN1, hN2⟩ := hu
  set Y : Set ℝ := Ioc 0 M.beta
  set S : Set ℝ := Ici 0
  have e1 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₁ u Y y h z = pd3₁ u' Y y h z :=
    fun y h' z hy hh hz => dwc (fun t ht => h t h' z ht hh hz) hy
  have e2 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₂ u S y h z = pd3₂ u' S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => h y t z hy ht hz) hh
  have e3 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z → pd3₃ u S y h z = pd3₃ u' S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => h y h' t hy hh ht) hz
  have e11 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₁ (pd3₁ u Y) Y y h z = pd3₁ (pd3₁ u' Y) Y y h z :=
    fun y h' z hy hh hz => dwc (fun t ht => e1 t h' z ht hh hz) hy
  have e22 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₂ (pd3₂ u S) S y h z = pd3₂ (pd3₂ u' S) S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => e2 y t z hy ht hz) hh
  have e33 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₃ (pd3₃ u S) S y h z = pd3₃ (pd3₃ u' S) S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => e3 y h' t hy hh ht) hz
  have e12 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₂ (pd3₁ u Y) S y h z = pd3₂ (pd3₁ u' Y) S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => e1 y t z hy ht hz) hh
  have e13 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₃ (pd3₁ u Y) S y h z = pd3₃ (pd3₁ u' Y) S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => e1 y h' t hy hh ht) hz
  have e32 : ∀ y h z, y ∈ Y → 0 ≤ h → 0 ≤ z →
      pd3₂ (pd3₃ u S) S y h z = pd3₂ (pd3₃ u' S) S y h z :=
    fun y h' z hy hh hz => dwc (fun t (ht : 0 ≤ t) => e3 y t z hy ht hz) hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hc.congr ?_
    rintro ⟨y, h', z⟩ ⟨hy, hh, hz⟩
    exact (h y h' z hy hh hz).symm
  · intro y h' z hy hh hz
    have := hpde y h' z hy hh hz
    rw [e11 y h' z hy hh.le hz.le, e1 y h' z hy hh.le hz.le, e22 y h' z hy hh.le hz.le,
      e2 y h' z hy hh.le hz.le, e33 y h' z hy hh.le hz.le, e3 y h' z hy hh.le hz.le,
      e12 y h' z hy hh.le hz.le, e13 y h' z hy hh.le hz.le, e32 y h' z hy hh.le hz.le,
      h y h' z hy hh.le hz.le] at this
    exact this
  · intro h' z hh hz
    rw [← e1 M.beta h' z ⟨hβ, le_rfl⟩ hh hz]
    exact hN1 h' z hh hz
  · intro y z hy hz
    rw [← e2 y 0 z hy le_rfl hz]
    exact hN2 y z hy hz

end BenchmarkTracking.Verification

open BenchmarkTracking.Verification

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ) (hZ : M.kappa2 < M.muZ)
    (hρ : M.alpha ^ 2 * |M.p| / (2 * (1 - M.p)) + M.muZ < ρ) (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    (∀ r h z : ℝ, 0 ≤ r → 0 ≤ h → 0 ≤ z →
      expect1 M ρ Pr B r < ∞ ∧ expect2 M ρ Pr B r z < ∞ ∧ expect3 M ρ Pr B r h < ∞) ∧
    (∀ h z : ℝ, 0 ≤ h → 0 ≤ z →
      StrictConvexOn ℝ (Ioc 0 M.beta) (fun y => uHat M ρ Pr B y h z)) ∧
    IsClassicalSolDual M ρ (uHat M ρ Pr B) := by
  have hβ : 0 < M.beta := hM.2.2.2.2.2.2.2.1
  have hp1 : M.p < 1 := hM.2.2.2.2.2.2.2.2.1
  have h1p : 0 < 1 - M.p := by linarith
  have hρZ : M.muZ < ρ := by
    have : 0 ≤ M.alpha ^ 2 * |M.p| / (2 * (1 - M.p)) := by positivity
    linarith
  obtain ⟨hfin12, hl, -, hexpl⟩ := lemma_3_2 M hM ρ hρ0 hρp hρ hZ Pr B hB
  obtain ⟨-, hψ⟩ := prop_3_5_existence M hM ρ hρ0 hσB Pr B hB
  have hrep := prop_3_5_representation M hM ρ hρ0 Pr B hB (psiRep M ρ Pr B) hψ
    (psi_bounded M hM ρ hρ0 hσB Pr B hB)
  have hR36 := remark_3_6 M hM ρ hρ0 hσB Pr B hB
  have hEX := eq_3_9_lr_add_lrr_pos M hM ρ hρp hρZ hZ
  have hpos : ∀ r h z : ℝ, 0 < r → 0 ≤ h → 0 ≤ z →
      0 < pd2₁ (lRep M ρ Pr B) (Ici 0) r z + pd2₁ (pd2₁ (lRep M ρ Pr B) (Ici 0)) (Ici 0) r z +
        pd2₁ (psiRep M ρ Pr B) (Ici 0) r h + pd2₁ (pd2₁ (psiRep M ρ Pr B) (Ici 0)) (Ici 0) r h := by
    intro r h z hr hh hz
    obtain ⟨c1, c2⟩ := pd_congr2 _ _ hexpl r z hr.le hz
    rw [c1, c2]
    have := hEX r z hr.le hz
    have := hR36 r h hr.le hh
    linarith
  obtain ⟨hdual, hconv⟩ := dual_change_of_variables M hβ ρ (lRep M ρ Pr B) (psiRep M ρ Pr B) hl hψ hpos
  have hu : ∀ y h z, y ∈ Ioc 0 M.beta → 0 ≤ h → 0 ≤ z →
      lRep M ρ Pr B (-Real.log (y / M.beta)) z + psiRep M ρ Pr B (-Real.log (y / M.beta)) h =
        uHat M ρ Pr B y h z := by
    intro y h z hy hh hz
    have hr : 0 ≤ -Real.log (y / M.beta) := by
      have : y / M.beta ≤ 1 := (div_le_one hβ).mpr hy.2
      have : Real.log (y / M.beta) ≤ 0 := Real.log_nonpos (div_pos hy.1 hβ).le this
      linarith
    rw [(hrep _ h hr hh).2]
    simp only [uHat, vRep, lRep]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro r h z hr hh hz
    exact ⟨(hfin12 r z hr hz).1, (hfin12 r z hr hz).2, (hrep r h hr hh).1⟩
  · intro h z hh hz
    exact (hconv h z hh hz).congr (fun y hy => hu y h z hy hh hz)
  · exact dual_congr M hβ ρ _ _ hu hdual
