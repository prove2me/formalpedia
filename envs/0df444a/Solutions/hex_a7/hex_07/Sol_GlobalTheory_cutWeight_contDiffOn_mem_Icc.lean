-- Prove2me | solution 1 for GlobalTheory.cutWeight_contDiffOn_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:45:40.597412+00:00
-- url     : https://prove2.me/submissions/4c042665-cd66-4e0e-887f-816a166be683

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_c5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutWeightContDiffOnMemIcc
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {χ : ℝ → ℝ}, IsCutoff χ → ∀ (κ : ℝ) {R : ℝ}, 2 ≤ R →
    ∀ {U : Set (ι → ℂ)} {r : (ι → ℂ) → ℝ}, ContDiffOn ℝ ∞ r U → (∀ z ∈ U, Real.exp 1 ≤ r z) →
    ContDiffOn ℝ ∞ (cutWeight χ κ R r) U ∧ ∀ z ∈ U, cutWeight χ κ R r z ∈ Icc (0 : ℝ) 1 := by
  intro ι _ χ hχ κ R hR U r hr hre
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hrpos : ∀ z ∈ U, 0 < r z := fun z hz => lt_of_lt_of_le (Real.exp_pos 1) (hre z hz)
  have hlogr : ∀ z ∈ U, 1 ≤ Real.log (r z) := by
    intro z hz
    rw [Real.le_log_iff_exp_le (hrpos z hz)]
    exact hre z hz
  have hq : ∀ z ∈ U, 0 ≤ Real.log (r z) / Real.log R := fun z hz =>
    div_nonneg (by linarith [hlogr z hz]) hlogR.le
  have hden : ∀ z ∈ U, 1 ≤ 1 + (r z / R) ^ κ := fun z hz => by
    have : 0 ≤ (r z / R) ^ κ := Real.rpow_nonneg (div_nonneg (hrpos z hz).le hRpos.le) κ
    linarith
  refine ⟨?_, ?_⟩
  · have hL : ContDiffOn ℝ ∞ (fun z => Real.log (r z) / Real.log R) U :=
      (hr.log fun z hz => (hrpos z hz).ne').div_const _
    have hC : ContDiffOn ℝ ∞ (fun z => χ (Real.log (r z) / Real.log R)) U :=
      hχ.smooth.comp hL (fun z hz => hq z hz)
    have hP : ContDiffOn ℝ ∞ (fun z => (r z / R) ^ κ) U :=
      (hr.div_const R).rpow_const_of_ne fun z hz => (div_pos (hrpos z hz) hRpos).ne'
    have hD : ContDiffOn ℝ ∞ (fun z => 1 + (r z / R) ^ κ) U := contDiffOn_const.add hP
    exact hC.div hD fun z hz => (lt_of_lt_of_le one_pos (hden z hz)).ne'
  · intro z hz
    have hm := hχ.mem _ (hq z hz)
    unfold cutWeight
    refine ⟨div_nonneg hm.1 (by linarith [hden z hz]), ?_⟩
    exact div_le_one_of_le₀ (le_trans hm.2 (hden z hz)) (by linarith [hden z hz])
end GlobalTheory
