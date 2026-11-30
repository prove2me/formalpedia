-- Prove2me | solution 1 for GlobalTheory.PoincareLevi.levi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:35:16.58071+00:00
-- url     : https://prove2.me/submissions/78581356-bdd4-45fc-9055-010202f539fb

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPsh
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_PoincareLevi_rFun_chart
import Theorems.hex_47.hex_b9.Thm_GlobalTheory_ChernCompare_compat_self
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_ChernCompare_levi_base_compat
import Theorems.hex_9f.hex_fa.Thm_GlobalTheory_ChernCompare_pot_contDiffAt
import Theorems.hex_0d.hex_97.Thm_GlobalTheory_LeviLogChain_levi_add_of
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_LeviLogChain_levi_const_mul_of
import Theorems.hex_f0.hex_31.Thm_GlobalTheory_LeviLogChain_levi_log
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_LeviLogChain_levi_sum_of
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt Filter Topology
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.PoincareLevi
noncomputable section
namespace GlobalTheory.PoincareLevi
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ)
    (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (x : X) (j : Fin A.n), ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (α.U x ∩ (boundary σ)ᶜ),
      ∀ w : Fin d → ℂ, 0 ≤ levi ((fun z => α.φ x z + pFun Λ σ c z / 2) ∘ (A.chart j).symm) y w := by
  intro d X _ A m α Λ σ c hB x j y hy w
  obtain ⟨hαP, hαpos, hΛ, hc0, K, hK, hcK⟩ := hB
  have hyt : y ∈ (A.chart j).target := hy.1
  have hbx : (A.chart j).symm y ∈ α.U x := hy.2.1
  have hσb : ∀ i, σ i ((A.chart j).symm y) ((A.chart j).symm y) ≠ 0 :=
    fun i h => hy.2.2 ⟨i, h⟩
  have hloc := fun i => rFun_chart (hΛ i).1 (hΛ i).2.1 j hyt (hσb i) w
  have he : 0 < Real.exp 1 := Real.exp_pos 1

  have hr : ∀ i, Real.exp 1 ≤ (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y := by
    intro i
    have h1 := (hΛ i).2.2.2 ((A.chart j).symm y)
    simp only [normSec] at h1
    have h0 : 0 ≤ ‖σ i ((A.chart j).symm y) ((A.chart j).symm y)‖ *
        Real.exp (-(Λ i).φ ((A.chart j).symm y) ((A.chart j).symm y)) := by positivity
    have := Real.log_nonpos h0 h1
    simp only [Function.comp_apply, rFun, logNormSec]
    linarith
  have hrpos : ∀ i, 0 < (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y := fun i => he.trans_le (hr i)

  have hα : ContDiffAt ℝ 2 (α.φ x ∘ (A.chart j).symm) y :=
    GlobalTheory.ChernCompare.pot_contDiffAt hαP (GlobalTheory.ChernCompare.compat_self A j) x hyt hbx
  have hLa : 0 ≤ levi (α.φ x ∘ (A.chart j).symm) y w := by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [levi_zero]
    · exact (hαpos x j y ⟨hyt, hbx⟩ w hw).le
  have hαb : levi (α.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y w =
      levi (α.φ x ∘ (A.chart j).symm) y w :=
    GlobalTheory.ChernCompare.levi_base_compat hαP (GlobalTheory.ChernCompare.compat_self A j) x hyt hbx w

  have hbd : ∀ i, levi ((Λ i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) y w ≤
      K i * levi (α.φ x ∘ (A.chart j).symm) y w := by
    intro i
    have hαb' : ContDiffAt ℝ 2 (α.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y :=
      GlobalTheory.ChernCompare.pot_contDiffAt hαP (GlobalTheory.ChernCompare.compat_self A j) _ hyt (α.mem_U _)
    have hΛb : ContDiffAt ℝ 2 ((Λ i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) y :=
      GlobalTheory.ChernCompare.pot_contDiffAt (hΛ i).1 (GlobalTheory.ChernCompare.compat_self A j) _ hyt
        ((Λ i).mem_U _)
    have hmem : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹'
        (α.rsmul (K i) + Λ i).U ((A.chart j).symm y) := by
      refine ⟨hyt, ?_⟩
      show (A.chart j).symm y ∈ α.U ((A.chart j).symm y) ∩ (Λ i).U ((A.chart j).symm y)
      exact ⟨α.mem_U _, (Λ i).mem_U _⟩
    have hmem' : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹'
        (α.rsmul (K i) + (Λ i).rsmul (-1)).U ((A.chart j).symm y) := by
      refine ⟨hyt, ?_⟩
      show (A.chart j).symm y ∈ α.U ((A.chart j).symm y) ∩ (Λ i).U ((A.chart j).symm y)
      exact ⟨α.mem_U _, (Λ i).mem_U _⟩
    have h1 := (hK i).2.2 ((A.chart j).symm y) j y hmem' w
    have e1 : ((α.rsmul (K i) + (Λ i).rsmul (-1)).φ ((A.chart j).symm y) ∘ (A.chart j).symm) =
        fun u => K i * (α.φ ((A.chart j).symm y) ∘ (A.chart j).symm) u +
          (-1) * ((Λ i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) u := by
      funext u; rfl
    rw [e1, GlobalTheory.LeviLogChain.levi_add_of (contDiffAt_const.mul hαb') (contDiffAt_const.mul hΛb) w,
      GlobalTheory.LeviLogChain.levi_const_mul_of _ hαb' w, GlobalTheory.LeviLogChain.levi_const_mul_of _ hΛb w,
      hαb] at h1
    linarith

  have hlog : ∀ i, ContDiffAt ℝ 2
      (fun u => Real.log ((rFun (Λ i) (σ i) ∘ (A.chart j).symm) u)) y :=
    fun i => (hloc i).1.log (hrpos i).ne'
  have hS := GlobalTheory.LeviLogChain.levi_sum_of
    (fun i u => Real.log ((rFun (Λ i) (σ i) ∘ (A.chart j).symm) u)) hlog w Finset.univ
  have eF : ((fun z => α.φ x z + pFun Λ σ c z / 2) ∘ (A.chart j).symm) =
      fun u => (α.φ x ∘ (A.chart j).symm) u + -(c / 2) *
        ∑ i, Real.log ((rFun (Λ i) (σ i) ∘ (A.chart j).symm) u) := by
    funext u
    simp only [Function.comp_apply, pFun]
    ring
  rw [eF, GlobalTheory.LeviLogChain.levi_add_of hα (contDiffAt_const.mul hS.1) w,
    GlobalTheory.LeviLogChain.levi_const_mul_of _ hS.1 w, hS.2]
  simp only [GlobalTheory.LeviLogChain.levi_log (hloc _).1 (hrpos _) w, (hloc _).2]

  set La := levi (α.φ x ∘ (A.chart j).symm) y w with hLadef
  have hterm : ∀ i, 2 * levi ((Λ i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) y w /
        (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y -
      ((fderiv ℝ (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y w ^ 2 +
        fderiv ℝ (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y (Complex.I • w) ^ 2) / 4) /
        (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y ^ 2 ≤ 2 * K i * La / Real.exp 1 := by
    intro i
    have hq : 0 ≤ ((fderiv ℝ (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y w ^ 2 +
        fderiv ℝ (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y (Complex.I • w) ^ 2) / 4) /
        (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y ^ 2 := by positivity
    have hKL : 0 ≤ K i * La := mul_nonneg (hK i).1 hLa
    have a1 : 2 * levi ((Λ i).φ ((A.chart j).symm y) ∘ (A.chart j).symm) y w /
        (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y ≤
        2 * K i * La / (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y := by
      apply div_le_div_of_nonneg_right _ (hrpos i).le
      have := hbd i
      linarith
    have a2 : 2 * K i * La / (rFun (Λ i) (σ i) ∘ (A.chart j).symm) y ≤ 2 * K i * La / Real.exp 1 :=
      div_le_div_of_nonneg_left (by linarith) he (hr i)
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcS : c * (2 * (∑ i, K i) * La / Real.exp 1) ≤ La := by
    rw [mul_div_assoc', div_le_iff₀ he]
    nlinarith
  nlinarith
end GlobalTheory.PoincareLevi
