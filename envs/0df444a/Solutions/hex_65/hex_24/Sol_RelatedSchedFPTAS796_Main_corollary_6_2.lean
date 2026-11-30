-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.corollary_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:44:33.386744+00:00
-- url     : https://prove2.me/submissions/28efd977-1b09-4210-9ba1-0423dc089d75

import Theorems.hex_b2.hex_b9.Thm_RelatedSchedFPTAS796_Main_theorem_1_5

set_option autoImplicit false


open RelatedSchedFPTAS796.Main
open scoped Pointwise BigOperators

private theorem sumsetKneser {G : Type*} [AddCommGroup G] [Finite G] (m : ℕ)
    (hm : 1 ≤ m) (S : Fin m → Set G) (hS : ∀ i, (S i).Nonempty) :
    (∑ i, (Nat.card (S i) : ℤ)) - ((m : ℤ) - 1) * Nat.card (symG (∑ i, S i)) ≤
      Nat.card ↥(∑ i, S i) := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    let T := ∑ i : Fin m, S i.succ
    have hT : T.Nonempty := by
      dsimp only [T]
      exact Finset.sum_induction (s := Finset.univ) (fun i : Fin m => S i.succ)
        (fun B : Set G => B.Nonempty) (fun _ _ => Set.Nonempty.add)
        ⟨0, by simp⟩ (fun i _ => hS i.succ)
    have lower := (RelatedSchedFPTAS796.Main.theorem_1_5 (S 0) T (hS 0) hT)
    have tail := ih hpos (fun i => S i.succ) (fun i => hS i.succ)
    have hstab : symG T ≤ symG (S 0 + T) := by
      intro g hg
      change g +ᵥ T = T at hg
      change g +ᵥ (S 0 + T) = S 0 + T
      ext x
      constructor
      · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        refine ⟨a, ha, g + b, ?_, by change a + (g + b) = g + (a + b); abel⟩
        rw [← hg]
        exact ⟨b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [← hg] at hb
        obtain ⟨c, hc, rfl⟩ := hb
        exact ⟨a + c, ⟨a, ha, c, hc, rfl⟩, by change g + (a + c) = a + (g + c); abel⟩
    have hcard : (Nat.card (symG T) : ℤ) ≤ Nat.card (symG (S 0 + T)) := by
      exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion hstab) (Set.inclusion_injective hstab)
    change _ ≤ (Nat.card ↥(S 0 + T) : ℤ)
    change (∑ i : Fin m, (Nat.card (S i.succ) : ℤ)) -
      ((m : ℤ) - 1) * Nat.card (symG T) ≤ Nat.card T at tail
    have mul := mul_le_mul_of_nonneg_left hcard (show 0 ≤ (m : ℤ) - 1 by omega)
    change ((Nat.card (S 0) : ℤ) + ∑ i : Fin m, (Nat.card (S i.succ) : ℤ)) -
      (((m + 1 : ℕ) : ℤ) - 1) * Nat.card (symG (S 0 + T)) ≤ Nat.card ↥(S 0 + T)
    push_cast
    linarith [lower.2.trans lower.1]


theorem solution {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (hΓ : Γ.FiniteIndex) (m : ℕ)
    (hm : 1 ≤ m) (S : Fin m → Set (Fin d → ℤ)) (hS : ∀ i, (S i).Nonempty) :
    (∑ i, (Nat.card (modL Γ (S i)) : ℤ)) - ((m : ℤ) - 1) * Nat.card (symZ Γ (∑ i, S i)) ≤
      Nat.card (modL Γ (∑ i, S i)) := by
  classical
  let _ : Γ.FiniteIndex := hΓ
  have hmap : modL Γ (∑ i, S i) = ∑ i, modL Γ (S i) := by
    unfold modL
    exact Set.image_finsetSum (QuotientAddGroup.mk' Γ) Finset.univ S
  simpa [symZ, hmap] using sumsetKneser m hm (fun i => modL Γ (S i))
    (fun i => (hS i).image _)


