-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulse_stage_reward_restart_exact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:04.825468+00:00
-- url     : https://prove2.me/submissions/27c3ae6e-7f4c-40fb-ac51-84a653e762aa

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (q θ x a d : ℝ) (hd : 0 < d) (T : ℝ≥0)
    (hT : tauPlus X (x+d) w = (T : WithTop ℝ≥0))
    (hAt : X T w = x+d) (hpre : ∀ s ≤ T, X s w ≤ x+d) :
    let Y := fun s (_ : Unit) => X (T+s) w - X T w
    (∀ s, supImpulseReserve X x a d (T+s) w = supImpulseReserve Y 0 a d s ()) →
    @Eq ℝ≥0∞ (supImpulseRuin X x a d w)
      ((T : ℝ≥0∞) + (show ℝ≥0∞ from supImpulseRuin Y 0 a d ())) →
    ∀ n, impulseStageReward X q θ x a d (n+1) w =
      ENNReal.ofReal (Real.exp (-q*(T : ℝ))) * impulseStageReward Y q θ 0 a d n () := by
  intro Y hR hClock n
  let A (m : ℕ) : ℝ≥0∞ := tauPlus X (x+(m : ℝ)*d) w
  let B (m : ℕ) : ℝ≥0∞ := tauPlus Y ((m : ℝ)*d) ()
  let σ : ℝ≥0∞ := supImpulseRuin X x a d w
  let τ : ℝ≥0∞ := supImpulseRuin Y 0 a d ()
  let E : ℝ := Real.exp (-q*(T : ℝ))
  change σ = (T : ℝ≥0∞) + τ at hClock
  have hShift (m : ℕ) : A (m+1) = (T : ℝ≥0∞) + B m := by
    let c := x + ((m+1 : ℕ) : ℝ)*d
    have hZ : x+d ≤ c := by
      have hm : (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
      dsimp only [c]
      linarith [mul_le_mul_of_nonneg_right hm hd.le]
    have hh := strict_upper_clock_translates_after_safe_prefix X w T c
      (fun s hs => (hpre s hs).trans hZ)
    have hTail : @Eq ℝ≥0∞ (tauPlus (fun s (_ : Unit) => X (T+s) w) c ()) (B m) := by
      unfold B Y tauPlus c
      congr 1
      ext j
      constructor <;> rintro ⟨s,hs,hj,h⟩ <;> exact ⟨s,hs,hj,by
        rw [hAt] at *; push_cast at *; linarith⟩
    exact hh.trans (congrArg (fun u : ℝ≥0∞ => (T : ℝ≥0∞)+u) hTail)
  have hUpper : σ < A ((n+1)+1) ↔ τ < B (n+1) := by
    rw [hShift (n+1), hClock, ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
  have hLower : A (n+1) ≤ σ ↔ n=0 ∨ B n ≤ τ := by
    by_cases hn : n=0
    · subst n
      have hT' : @Eq ℝ≥0∞ (tauPlus X (x+d) w) (T : ℝ≥0∞) := hT
      have ha : A (0+1) = (T : ℝ≥0∞) := by simpa [A] using hT' 
      rw [ha,hClock]
      simp
    · rw [hShift n,hClock,ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]
      simp [hn]
  have hV : supImpulsePayoff X q θ x a d w = E * supImpulsePayoff Y q θ 0 a d () := by
    generalize ht : supImpulseRuin Y 0 a d () = z
    cases z using WithTop.recTopCoe with
    | top =>
      have hσ : supImpulseRuin X x a d w = ⊤ := by
        change σ = (⊤ : ℝ≥0∞)
        have htop : τ = (⊤ : ℝ≥0∞) := ht
        simp [hClock,htop]
      unfold supImpulsePayoff
      rw [hσ,ht]
      simp
    | coe t =>
      have hσ : supImpulseRuin X x a d w = ((T+t : ℝ≥0) : WithTop ℝ≥0) := by
        change σ = ((T+t : ℝ≥0) : ℝ≥0∞)
        have ht' : τ = (t : ℝ≥0∞) := ht
        rw [hClock,ht',ENNReal.coe_add]
      unfold supImpulsePayoff
      rw [hσ,ht]
      simp only [hR, E, NNReal.coe_add, ← Real.exp_add]
      congr 1
      ring
  have hA : ((n+1 = 0 ∨ A (n+1) ≤ σ) ∧ σ < A ((n+1)+1)) ↔
      ((n=0 ∨ B n ≤ τ) ∧ τ < B (n+1)) := by
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_or, hLower, hUpper]
  unfold impulseStageReward
  simp only [zero_add]
  change (if ((n+1 = 0 ∨ A (n+1) ≤ σ) ∧ σ < A ((n+1)+1)) then _ else _) =
    ENNReal.ofReal E * if ((n=0 ∨ B n ≤ τ) ∧ τ < B (n+1)) then _ else _
  by_cases hi : ((n+1 = 0 ∨ A (n+1) ≤ σ) ∧ σ < A ((n+1)+1))
  · rw [if_pos hi, if_pos (hA.mp hi), hV, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [if_neg hi, if_neg (fun hj => hi (hA.mpr hj)), mul_zero]
