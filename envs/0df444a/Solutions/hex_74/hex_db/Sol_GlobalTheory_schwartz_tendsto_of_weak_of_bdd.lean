-- Prove2me | solution 1 for GlobalTheory.schwartz_tendsto_of_weak_of_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:31.06235+00:00
-- url     : https://prove2.me/submissions/9991fa46-968d-42f6-acac-3e6231a09fb8

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
import Theorems.hex_62.hex_d5.Thm_GlobalTheory_SchwartzWeakSeq_tendsto_of_forall_clm
import Theorems.hex_97.hex_e2.Thm_GlobalTheory_SchwartzWeakSeq_finiteDimensional_multilinear
import Theorems.hex_c7.hex_cf.Thm_GlobalTheory_SchwartzWeakSeq_norm_iteratedFDeriv_sub_le
import Theorems.hex_c9.hex_d6.Thm_GlobalTheory_SchwartzWeakSeq_eventually_norm_lt_on_compact
import Theorems.hex_50.hex_72.Thm_GlobalTheory_SchwInt_iterEvalCLM_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SchwInt.iterEvalCLM_apply



set_option autoImplicit false
open Filter Topology
open GlobalTheory
open SchwartzWeakSeq
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : ℕ → SchwartzMap V ℂ) (f₀ : SchwartzMap V ℂ)
    (hw : ∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, Tendsto (fun j => T (f j)) atTop (𝓝 (T f₀)))
    (hb : ∀ k n : ℕ, BddAbove (Set.range fun j => SchwartzMap.seminorm ℂ k n (f j))) :
    Tendsto f atTop (𝓝 f₀) := by
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  haveI := finiteDimensional_multilinear (V := V) n
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  have hpt : ∀ x, Tendsto (fun j => iteratedFDeriv ℝ n (⇑(f j - f₀)) x) atTop (𝓝 0) := by
    intro x
    have h1 : Tendsto (fun j => SchwInt.iterEvalCLM n x (f j)) atTop
        (𝓝 (SchwInt.iterEvalCLM n x f₀)) :=
      tendsto_of_forall_clm fun φ => hw (φ.comp (SchwInt.iterEvalCLM n x))
    have h2 := h1.sub_const (SchwInt.iterEvalCLM n x f₀)
    have he : ∀ j, iteratedFDeriv ℝ n (⇑(f j - f₀)) x =
        SchwInt.iterEvalCLM n x (f j) - SchwInt.iterEvalCLM n x f₀ := fun j => by
      rw [← map_sub]; rfl
    simp_rw [he]
    simpa using h2
  obtain ⟨B1, hB1⟩ := hb (k + 1) n
  obtain ⟨B2, hB2⟩ := hb 0 (n + 1)
  set M := B1 + SchwartzMap.seminorm ℂ (k + 1) n f₀ with hMdef
  set L := B2 + SchwartzMap.seminorm ℂ 0 (n + 1) f₀ with hLdef
  have hM : ∀ j, SchwartzMap.seminorm ℂ (k + 1) n (f j - f₀) ≤ M := fun j =>
    (map_sub_le_add _ _ _).trans (by linarith [(hB1 ⟨j, rfl⟩ : SchwartzMap.seminorm ℂ (k + 1) n (f j) ≤ B1)])
  have hL : ∀ j, SchwartzMap.seminorm ℂ 0 (n + 1) (f j - f₀) ≤ L := fun j =>
    (map_sub_le_add _ _ _).trans (by linarith [(hB2 ⟨j, rfl⟩ : SchwartzMap.seminorm ℂ 0 (n + 1) (f j) ≤ B2)])
  have hM0 : 0 ≤ M := (apply_nonneg _ _).trans (hM 0)
  have hL0 : 0 ≤ L := (apply_nonneg _ _).trans (hL 0)
  set R := 2 * M / ε + 1 with hRdef
  have hR : 0 < R := by positivity
  have hMR : M < ε / 2 * R := by
    have : ε / 2 * R = M + ε / 2 := by rw [hRdef]; field_simp; try ring
    linarith
  have hLip : ∀ j x y, ‖iteratedFDeriv ℝ n (⇑(f j - f₀)) x - iteratedFDeriv ℝ n (⇑(f j - f₀)) y‖
      ≤ L * ‖x - y‖ := fun j x y =>
    (norm_iteratedFDeriv_sub_le _ n x y).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))
  set δ := ε / (2 * (R ^ k + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hunif := eventually_norm_lt_on_compact (fun j => iteratedFDeriv ℝ n (⇑(f j - f₀))) L hL0
    hLip hpt (Metric.closedBall 0 R) (isCompact_closedBall 0 R) δ hδ
  filter_upwards [hunif] with j hj
  have hle : SchwartzMap.seminorm ℂ k n (f j - f₀) ≤ ε / 2 := by
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
    by_cases hx : ‖x‖ ≤ R
    · have h1 := hj x (by simpa using hx)
      have hRk : 0 ≤ R ^ k := by positivity
      have h2 : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
      have h3 : (R ^ k + 1) * δ = ε / 2 := by rw [hδdef]; field_simp; try ring
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(f j - f₀)) x‖ ≤ R ^ k * δ :=
            mul_le_mul h2 h1.le (norm_nonneg _) hRk
        _ ≤ (R ^ k + 1) * δ := by nlinarith
        _ = ε / 2 := h3
    · push_neg at hx
      have h1 := SchwartzMap.le_seminorm ℂ (k + 1) n (f j - f₀) x
      have h2 : ‖x‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(f j - f₀)) x‖) ≤ M := by
        rw [← mul_assoc, ← pow_succ']; exact h1.trans (hM j)
      have ha : 0 ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(f j - f₀)) x‖ := by positivity
      nlinarith
  exact hle.trans_lt (half_lt_self hε)
end GlobalTheory
