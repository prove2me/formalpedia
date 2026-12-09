-- Prove2me | solution 1 for Cycbp.linv_step_odd_one
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:34:09.619968+00:00
-- url     : https://prove2.me/submissions/28cba790-9c1d-4b99-a8ed-58f4d6805fe6

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD
import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem InSig.add {k : ℕ} {X Y : ℤ} (hX : InSig k X) (hY : InSig k Y) : InSig k (X + Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  exact ⟨a + c, b + d, by push_cast; ring⟩

end Cycbp

namespace Cycbp

theorem InSig.soo_of_eq {k : ℕ} {X Y : ℤ} (h : InSig k X) (e : X = Y) : InSig k Y := e ▸ h

/-- Telescoping over a run of odd steps. -/
theorem soo_run {k : ℕ} (j : ℕ → ℕ) (a : ℕ) :
    ∀ n, (∀ s, a ≤ s → s < a + n →
      InSig k (((k : ℤ) - 1) - ((j s : ℤ) - j (s + 1))) ∧
      InSig k (((k : ℤ) - 1) + ((j s : ℤ) - j (s + 1))) ∧ ¬ Even (j s + j (s + 1))) →
    InSig k ((n : ℤ) * ((k : ℤ) - 1) - ((j a : ℤ) - j (a + n))) ∧
    InSig k ((n : ℤ) * ((k : ℤ) - 1) + ((j a : ℤ) - j (a + n))) ∧
    (j a + j (a + n) + n) % 2 = 0
  | 0, _ => by
    refine ⟨⟨0, 0, by simp⟩, ⟨0, 0, by simp⟩, ?_⟩
    simp only [Nat.add_zero]; omega
  | n + 1, h => by
    obtain ⟨h1, h2, h3⟩ := soo_run j a n (fun s hs1 hs2 => h s hs1 (by omega))
    obtain ⟨g1, g2, g3⟩ := h (a + n) (by omega) (by omega)
    rw [Nat.even_iff] at g3
    have e : a + (n + 1) = a + n + 1 := by omega
    rw [e]
    refine ⟨(h1.add g1).soo_of_eq (by push_cast; ring), (h2.add g2).soo_of_eq (by push_cast; ring),
      by omega⟩

/-- Two consecutive even steps inside the triangle. -/
theorem soo_block {k : ℕ} (hk : 4 ≤ k) {p q : ℕ} (hp : p = 0 ∨ p = k - 2) (hq : q = 0 ∨ q = k - 2) :
    InSig k (2 * ((k : ℤ) - 1) - ((p : ℤ) - q)) ∧ InSig k (2 * ((k : ℤ) - 1) + ((p : ℤ) - q)) := by
  have hc : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp only [hc, Nat.cast_zero]
  · exact ⟨⟨1, 1, by push_cast; ring⟩, ⟨1, 1, by push_cast; ring⟩⟩
  · exact ⟨⟨2, 1, by push_cast; ring⟩, ⟨0, 1, by push_cast; ring⟩⟩
  · exact ⟨⟨0, 1, by push_cast; ring⟩, ⟨2, 1, by push_cast; ring⟩⟩
  · exact ⟨⟨1, 1, by push_cast; ring⟩, ⟨1, 1, by push_cast; ring⟩⟩

end Cycbp

open Cycbp

theorem solution {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ)
    {H : SimpleGraph (Fin (ℓ + 3))} {f : ℕ → Fin (ℓ + 3)} {x y : Fin (ℓ + 3)}
    (hf : IsPathFn H k f x y)
    (hinv : ∀ u v, H.Adj u v → LInv k 1 (pidx ℓ u) (pidx ℓ v))
    (htri : ∀ u v, H.Adj u v → Even (pidx ℓ u + pidx ℓ v) →
      (u.val = 0 ∨ u.val = ℓ + 1 ∨ u.val = k - 2) ∧ (v.val = 0 ∨ v.val = ℓ + 1 ∨ v.val = k - 2))
    (ho : ¬ Even (pidx ℓ x + pidx ℓ y)) :
    LInv k 2 (pidx ℓ x) (pidx ℓ y) := by
  have hx := hf.start
  have hy := hf.stop
  subst hx hy
  rw [Nat.even_iff] at heven
  have hT : ∀ u : Fin (ℓ + 3), (u.val = 0 ∨ u.val = ℓ + 1 ∨ u.val = k - 2) →
      (pidx ℓ u = 0 ∨ pidx ℓ u = k - 2) := by
    intro u hu; unfold pidx; split_ifs <;> omega
  have odd_step : ∀ s, s + 1 < k → ¬ Even (pidx ℓ (f s) + pidx ℓ (f (s + 1))) →
      InSig k (((k : ℤ) - 1) - ((pidx ℓ (f s) : ℤ) - pidx ℓ (f (s + 1)))) ∧
      InSig k (((k : ℤ) - 1) + ((pidx ℓ (f s) : ℤ) - pidx ℓ (f (s + 1)))) ∧
      ¬ Even (pidx ℓ (f s) + pidx ℓ (f (s + 1))) := by
    intro s hs hod
    obtain ⟨h1, h2⟩ := (hinv _ _ (hf.adj s hs)).1 hod
    rw [pow_one] at h1 h2
    exact ⟨h1, h2, hod⟩
  have hne : ∀ p q, p < k → q < k → p ≠ q → (f p).val ≠ (f q).val := by
    intro p q hp hq hpq e
    exact hpq (hf.inj p q hp hq (Fin.ext e))
  have two : ∀ s t, s < t → t + 1 < k → Even (pidx ℓ (f s) + pidx ℓ (f (s + 1))) →
      Even (pidx ℓ (f t) + pidx ℓ (f (t + 1))) → t = s + 1 := by
    intro s t hst ht hs' ht'
    by_contra hc
    obtain ⟨a1, a2⟩ := htri _ _ (hf.adj s (by omega)) hs'
    obtain ⟨b1, b2⟩ := htri _ _ (hf.adj t ht) ht'
    have := hne s (s + 1) (by omega) (by omega) (by omega)
    have := hne s t (by omega) (by omega) (by omega)
    have := hne s (t + 1) (by omega) (by omega) (by omega)
    have := hne (s + 1) t (by omega) (by omega) (by omega)
    have := hne (s + 1) (t + 1) (by omega) (by omega) (by omega)
    have := hne t (t + 1) (by omega) (by omega) (by omega)
    omega
  have hb : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  refine ⟨fun _ => ?_, fun he => absurd he ho⟩
  by_cases hall : ∀ s, s + 1 < k → ¬ Even (pidx ℓ (f s) + pidx ℓ (f (s + 1)))
  · obtain ⟨h1, h2, -⟩ := soo_run (k := k) (fun t => pidx ℓ (f t)) 0 (k - 1)
      (fun s _ hs2 => odd_step s (by omega) (hall s (by omega)))
    simp only [Nat.zero_add] at h1 h2
    rw [hb] at h1 h2
    exact ⟨h1.soo_of_eq (by ring), h2.soo_of_eq (by ring)⟩
  push Not at hall
  classical
  have hex : ∃ s, s + 1 < k ∧ Even (pidx ℓ (f s) + pidx ℓ (f (s + 1))) := hall
  set t := Nat.find hex with htdef
  obtain ⟨ht, hte⟩ := Nat.find_spec hex
  rw [← htdef] at ht hte
  have hmin : ∀ s, s < t → ¬ Even (pidx ℓ (f s) + pidx ℓ (f (s + 1))) := by
    intro s hs he
    exact Nat.find_min hex hs ⟨by omega, he⟩
  obtain ⟨r1, r2, r3⟩ := soo_run (k := k) (fun t => pidx ℓ (f t)) 0 t
    (fun s _ hs2 => odd_step s (by omega) (hmin s (by omega)))
  simp only [Nat.zero_add] at r1 r2 r3
  by_cases h2 : t + 2 < k ∧ Even (pidx ℓ (f (t + 1)) + pidx ℓ (f (t + 1 + 1)))
  · obtain ⟨h2k, h2e⟩ := h2
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = t + 2 + m := ⟨k - 1 - (t + 2), by omega⟩
    obtain ⟨q1, q2, -⟩ := soo_run (k := k) (fun t => pidx ℓ (f t)) (t + 2) m
      (fun s hs1 hs2 => by
        refine odd_step s (by omega) (fun he => ?_)
        have := two t s (by omega) (by omega) hte he
        omega)
    simp only [← hm] at q1 q2
    obtain ⟨a1, -⟩ := htri _ _ (hf.adj t ht) hte
    obtain ⟨-, a2⟩ := htri _ _ (hf.adj (t + 1) (by omega)) h2e
    rw [show t + 1 + 1 = t + 2 by omega] at a2
    obtain ⟨bl1, bl2⟩ := soo_block hk (hT _ a1) (hT _ a2)
    have hmz : (t : ℤ) + 2 + m + 1 = k := by omega
    refine ⟨(r1.add (bl1.add q1)).soo_of_eq ?_, (r2.add (bl2.add q2)).soo_of_eq ?_⟩
    · linear_combination ((k : ℤ) - 1) * hmz
    · linear_combination ((k : ℤ) - 1) * hmz
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = t + 1 + m := ⟨k - 1 - (t + 1), by omega⟩
    obtain ⟨-, -, q3⟩ := soo_run (k := k) (fun t => pidx ℓ (f t)) (t + 1) m
      (fun s hs1 hs2 => by
        refine odd_step s (by omega) (fun he => ?_)
        have := two t s (by omega) (by omega) hte he
        subst this
        exact h2 ⟨by omega, he⟩)
    simp only [← hm] at q3
    rw [Nat.even_iff] at hte ho
    omega
