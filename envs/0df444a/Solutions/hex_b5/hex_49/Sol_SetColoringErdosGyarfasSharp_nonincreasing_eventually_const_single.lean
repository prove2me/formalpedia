-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.nonincreasing_eventually_const_single
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:37:21.552197+00:00
-- url     : https://prove2.me/submissions/6caffaab-7bbc-42d2-9044-86e22d049e7e

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution (v : Nat) :
    ∀ (h : Nat → Nat), h 0 ≤ v → (∀ k, h (k + 1) ≤ h k) → ∃ K, ∀ k, K ≤ k → h k = h K := by
  induction v with
  | zero =>
    intro h h0 hmono
    refine ⟨0, fun k _ => ?_⟩
    have hle : ∀ m, h m ≤ h 0 := by
      intro m
      induction m with
      | zero => exact Nat.le_refl _
      | succ r ihr => exact Nat.le_trans (hmono r) ihr
    have := hle k
    omega
  | succ v' ih =>
    intro h h0 hmono
    have hle_trans : ∀ a b, a ≤ b → h b ≤ h a := by
      intro a b hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact Nat.le_refl _
      | succ m ihm =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmono m) (ihm (by omega))
    rcases Classical.em (∃ k, h k < h 0) with ⟨k0, hk0⟩ | hnone
    · have h0' : h k0 ≤ v' := by omega
      rcases ih (fun j => h (k0 + j)) (by rw [Nat.add_zero]; exact h0')
        (fun j => by rw [← Nat.add_assoc]; exact hmono (k0 + j))
        with ⟨K', hK'⟩
      refine ⟨k0 + K', fun k hk => ?_⟩
      have hk_eq : k = k0 + (k - k0) := by omega
      rw [hk_eq]
      exact hK' (k - k0) (by omega)
    · refine ⟨0, fun k _ => ?_⟩
      have hle := hle_trans 0 k (Nat.zero_le k)
      have hnotlt : ¬ h k < h 0 := fun hlt => hnone ⟨k, hlt⟩
      omega
