-- Prove2me | solution 1 for MayersUSQC.theorem_1_mmax_zero
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:43:40.024949+00:00
-- url     : https://prove2.me/submissions/6b21fba7-7df9-4cc7-9b6c-809e9492458f

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

open MayersUSQC

private lemma empty_key_privacy {V : Type*} {m : V → ℕ} (p : KeyView V m → ℝ)
    (hm : ∀ v, m v = 0) : privacySum p = 0 := by
  have hlog (x : KeyView V m) : Real.logb 2 (condKey p x) = 0 := by
    obtain ⟨v,k⟩ := x
    have he : probView p v = p ⟨v,k⟩ := by
      unfold probView
      apply Fintype.sum_eq_single k
      intro j hj
      exact (hj (by
        funext i
        have hi := i.isLt
        have hzero := hm v
        omega)).elim
    change Real.logb 2 (p ⟨v,k⟩ / probView p v) = 0
    rw [he]
    by_cases hz : p ⟨v,k⟩ = 0
    · simp [hz, Real.logb]
    · simp [div_self hz, Real.logb]
  unfold privacySum
  refine Eq.trans (b := ∑' _ : ℕ, (0:ℝ)) ?_ tsum_zero
  apply tsum_congr
  intro l
  by_cases hl : l = 0
  · simp [hl, condEntropyLen, hlog]
  · have hprob : probLen p l = 0 := by
      simp [probLen, hm, Ne.symm hl]
    rw [hprob, zero_mul]

theorem solution (N : ℕ) (P : Params) (_hδ : 0 < P.δ) (_hpT : 0 < P.pT) (_hpT1 : P.pT ≤ 1)
    (_hε : 0 < P.ε) (_hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (_hB : IsBobDetector B)
    (_hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) (hmmax0 : P.mmax = 0) :
    let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
    let γ := Real.sqrt μ
    let η := 2 * Real.sqrt γ + γ
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
    let σ := η + Real.sqrt (2 * η)
    privacySum (origLaw P rule X1 B S false) ≤ σ / Real.log 2 + (P.mmax : ℝ) * ξ := by

  have hz (v : OrigView N rule J) : finalLen P rule X1 v = 0 := by
    unfold finalLen
    split
    · rename_i hv
      exact Nat.eq_zero_of_le_zero (hv.2.2.2.2.2.trans_eq hmmax0)
    · rfl
  dsimp only
  rw [empty_key_privacy _ hz, hmmax0, Nat.cast_zero, zero_mul, add_zero]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity
