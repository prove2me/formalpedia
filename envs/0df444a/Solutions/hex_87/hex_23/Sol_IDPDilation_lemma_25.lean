-- Prove2me | solution 1 for IDPDilation.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:50.850337+00:00
-- url     : https://prove2.me/submissions/2e78c8d9-62cf-4ac8-bcae-7fd16201dc69

import Theorems.hex_10.hex_8d.Thm_IDPDilation_claim_25_1

open Finset

namespace IDPDilation.L25Aux

theorem split_sub {m Δ : ℕ} (x xh : (Fin m → Fin (2 * Δ + 1)) → ℕ) (hle : ∀ κ, xh κ ≤ x κ) :
    (∑ κ, (x κ - xh κ)) + ∑ κ, xh κ = ∑ κ, x κ ∧
    ∀ i : Fin m, ∑ κ, ((x κ - xh κ : ℕ) : ℤ) * ((κ i : ℤ) - Δ) =
      ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) - ∑ κ, (xh κ : ℤ) * ((κ i : ℤ) - Δ) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun κ _ => Nat.sub_add_cancel (hle κ))
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    rw [Nat.cast_sub (hle κ)]; ring

theorem step (m Δ N' C : ℕ)
    (hc : ∀ (e0 : ℕ) (e : Fin m → ℤ), C * N' ≤ e0 →
      ∃ eh : Fin m → ℤ, ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = e0 → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i) →
        ∃ xh : (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, xh κ ≤ x κ) ∧ ∑ κ, xh κ = N' ∧
          ∀ i, ∑ κ, (xh κ : ℤ) * ((κ i : ℤ) - Δ) = eh i) :
    ∀ (j e0 : ℕ) (e : Fin m → ℤ), (C + j) * N' ≤ e0 →
      ∃ E : Fin m → ℤ, ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = e0 → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i) →
        ∃ y : (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, y κ ≤ x κ) ∧ ∑ κ, y κ = j * N' ∧
          ∀ i, ∑ κ, (y κ : ℤ) * ((κ i : ℤ) - Δ) = E i := by
  intro j
  induction j with
  | zero =>
    intro e0 e _
    refine ⟨0, fun x _ _ => ⟨0, fun κ => Nat.zero_le _, by simp, fun i => by simp⟩⟩
  | succ j ih =>
    intro e0 e h
    have h1 : (C + (j + 1)) * N' = (C + j) * N' + N' := by ring
    have h2 : C * N' ≤ (C + j) * N' := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    obtain ⟨eh, heh⟩ := hc e0 e (by omega)
    obtain ⟨E', hE'⟩ := ih (e0 - N') (e - eh) (by omega)
    refine ⟨eh + E', fun x hx hxe => ?_⟩
    obtain ⟨xh, hle, hs, ha⟩ := heh x hx hxe
    obtain ⟨hsum, hA⟩ := split_sub x xh hle
    obtain ⟨y', hle', hs', ha'⟩ := hE' (fun κ => x κ - xh κ) (by omega)
      (fun i => by rw [hA i, hxe i, ha i]; rfl)
    refine ⟨fun κ => xh κ + y' κ, fun κ => by have := hle' κ; have := hle κ; simp only at this ⊢; omega, ?_, fun i => ?_⟩
    · rw [Finset.sum_add_distrib, hs, hs']; ring
    · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, ha, ha', Pi.add_apply]

end IDPDilation.L25Aux

open IDPDilation.L25Aux in
theorem solution (m Δ : ℕ) : ∃ N : ℕ, 0 < N ∧
    N ≤ (m + 1) * ((2 * Δ + 1) ^ m + 1) * 16 ^ (2 * ((m + 1) * Δ) ^ ((m + 1) ^ 2)) ∧
    ∀ (k : ℕ) (b : Fin m → ℤ), ∃ bs : Fin k → Fin m → ℤ,
      ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = k * N → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = b i) →
        ∃ xs : Fin k → (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, ∑ l, xs l κ = x κ) ∧
          ∀ l, ∑ κ, xs l κ = N ∧ ∀ i, ∑ κ, (xs l κ : ℤ) * ((κ i : ℤ) - Δ) = bs l i := by
  obtain ⟨N', hpos, hbd, hc⟩ := IDPDilation.claim_25_1 m Δ
  set C := (m + 1) * ((2 * Δ + 1) ^ m + 1) with hC
  have hCpos : 0 < C := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨C * N', Nat.mul_pos hCpos hpos, Nat.mul_le_mul_left _ hbd, ?_⟩
  intro k
  induction k with
  | zero =>
    intro b
    refine ⟨Fin.elim0, fun x hx _ => ⟨Fin.elim0, fun κ => ?_, fun l => Fin.elim0 l⟩⟩
    have h0 : ∀ κ ∈ (Finset.univ : Finset _), x κ = 0 := by
      rw [← Finset.sum_eq_zero_iff]; simpa using hx
    simp [h0 κ (Finset.mem_univ _)]
  | succ k ih =>
    intro b
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine ⟨fun _ => b, fun x hx hxb => ⟨fun _ => x, fun κ => by simp, fun l => ⟨by simpa using hx, hxb⟩⟩⟩
    · obtain ⟨E, hE⟩ := step m Δ N' C hc C ((k + 1) * (C * N')) b (by
        have : (C + C) * N' = 2 * (C * N') := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega))
      obtain ⟨bs', hbs'⟩ := ih (b - E)
      refine ⟨Fin.cons E bs', fun x hx hxb => ?_⟩
      obtain ⟨y, hle, hs, ha⟩ := hE x hx hxb
      obtain ⟨hsum, hA⟩ := split_sub x y hle
      have hk1 : (k + 1) * (C * N') = k * (C * N') + C * N' := by ring
      obtain ⟨xs', hxs1, hxs2⟩ := hbs' (fun κ => x κ - y κ) (by omega)
        (fun i => by rw [hA i, hxb i, ha i]; rfl)
      refine ⟨Fin.cons y xs', fun κ => ?_, fun l => ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hxs1 κ]; have := hle κ; omega
      · refine Fin.cases ?_ (fun l => ?_) l
        · simp only [Fin.cons_zero]; exact ⟨hs, ha⟩
        · simp only [Fin.cons_succ]; exact hxs2 l
