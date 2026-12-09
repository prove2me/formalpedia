-- Prove2me | solution 1 for FMS1.StepBridge.pathAround
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:10:18.44779+00:00
-- url     : https://prove2.me/submissions/810f8b82-daf7-4e4f-bdb4-feaf669432b7

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath

namespace FMS1.StepBridge
end FMS1.StepBridge
open FMS1 FMS1.StepBridge
open SimpleGraph
variable {V : Type*}

/-- Going once around the cycle, starting at `b` and ending at `a`, where `b` follows `a`. -/
theorem solution {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} (c : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hadj : ∀ i j, i < k → j < k → CAdj k i j → G'.Adj (c i) (c j)) {a b : ℕ} (ha : a < k)
    (hb : b < k) (hab : b = a + 1 ∨ (b = 0 ∧ a + 1 = k))
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = c a ∧ v = c b) ∨ (u = c b ∧ v = c a)) :
    Cycbp.HasKPath G k (c b) (c a) := by
  let idx : ℕ → ℕ := fun t => if b + t < k then b + t else b + t - k
  have hidx : ∀ t, t < k → idx t < k := fun t ht => by
    simp only [idx]; split_ifs <;> omega
  refine Cycbp.IsPathFn.hasKPath (f := fun t => c (idx t)) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp only [idx]; rw [if_pos (by omega), Nat.add_zero]
  · show c (idx (k - 1)) = c a
    congr 1
    simp only [idx]; split_ifs <;> omega
  · intro t ht
    have hi := hidx t (by omega)
    have hj := hidx (t + 1) ht
    have hc : CAdj k (idx t) (idx (t + 1)) := by
      simp only [CAdj, idx]; split_ifs <;> omega
    have h' := hadj _ _ hi hj hc
    by_contra hn
    rcases hnew _ _ h' hn with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hinj _ _ hi ha e1
      have := hinj _ _ hj hb e2
      simp only [idx] at *; split_ifs at * <;> omega
    · have := hinj _ _ hi hb e1
      have := hinj _ _ hj ha e2
      simp only [idx] at *; split_ifs at * <;> omega
  · intro i j hi hj e
    have := hinj _ _ (hidx i hi) (hidx j hj) e
    simp only [idx] at this; split_ifs at this <;> omega
