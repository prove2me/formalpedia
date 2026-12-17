-- Prove2me | solution 1 for YeGoel2026.hk_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:15:37.597294+00:00
-- url     : https://prove2.me/submissions/9c7aeadf-17ad-4ced-922e-7078074d209b

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib
namespace YeGoel2026

theorem _root_.solution {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x) :
    hkStep x = x ↔ ∀ i j : Fin n, |x i - x j| ≤ 1 → x i = x j := by
  have gen : ∀ μ : Fin n → ℝ, (∀ k, 0 < μ k) → (wStep x μ = x ↔ ∀ i j : Fin n, |x i - x j| ≤ 1 → x i = x j) := by
    intro μ hμ
    constructor
    · intro hfix i j hij
      by_contra hne
      classical
      let S : Finset (Fin n) := Finset.univ.filter (fun a => ∃ b, |x a - x b| ≤ 1 ∧ x a ≠ x b)
      have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij, hne⟩⟩
      obtain ⟨a, haS, hamin⟩ := S.exists_min_image (fun a => (a : ℕ)) hS
      obtain ⟨b, hb1, hb2⟩ := (Finset.mem_filter.mp haS).2
      have hge : ∀ k ∈ seen x a, x a ≤ x k := by
        intro k hk
        by_contra hlt; push_neg at hlt
        have hk' : |x a - x k| ≤ 1 := by simpa [seen] using hk
        have hkS : k ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_, ne_of_lt hlt⟩
          rw [abs_sub_comm]; exact hk'
        have h1 := hamin k hkS
        have h2 : a ≤ k := Fin.le_iff_val_le_val.mpr h1
        linarith [hx h2]
      have hbmem : b ∈ seen x a := by simp [seen, hb1]
      have hpos : 0 < seenMass x μ a := Finset.sum_pos (fun j _ => hμ j) ⟨b, hbmem⟩
      have hlt : x a < wStep x μ a := by
        unfold wStep
        rw [lt_div_iff₀ hpos, seenMass, Finset.mul_sum]
        apply Finset.sum_lt_sum
        · intro k hk; nlinarith [hge k hk, hμ k]
        · exact ⟨b, hbmem, by nlinarith [lt_of_le_of_ne (hge b hbmem) hb2, hμ b]⟩
      rw [hfix] at hlt; exact lt_irrefl _ hlt
    · intro h
      funext a
      have hamem : a ∈ seen x a := by simp [seen]
      have hpos : 0 < seenMass x μ a := Finset.sum_pos (fun j _ => hμ j) ⟨a, hamem⟩
      unfold wStep
      rw [div_eq_iff hpos.ne', seenMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : |x a - x k| ≤ 1 := by simpa [seen] using hk
      rw [h a k hk']; ring
  have e : hkStep x = wStep x (fun _ => 1) := by
    funext i; simp [hkStep, wStep, seenMass]
  rw [e]; exact gen _ (fun _ => one_pos)

end YeGoel2026

