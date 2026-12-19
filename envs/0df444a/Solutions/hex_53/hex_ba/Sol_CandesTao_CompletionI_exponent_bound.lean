-- Prove2me | solution 1 for CandesTao.CompletionI.exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T17:00:32.25949+00:00
-- url     : https://prove2.me/submissions/1f745ef0-b740-4001-a791-c16d2dc0694c

import Definitions.hex_86.hex_a7.Def_CandesTao_CompletionI_AdmissiblePair

open CandesTao.CompletionI

namespace P4CT

variable {j k : ℕ}

theorem pos_inj (x y : PathIndex j k) (h : x.pos = y.pos) : x = y := by
  obtain ⟨i, μ, l⟩ := x
  obtain ⟨i', μ', l'⟩ := y
  unfold PathIndex.pos at h
  have hl := l.isLt
  have hl' := l'.isLt
  have hk : 0 < k + 1 := by omega
  have h1 : (i.val * 2 + μ.val) = (i'.val * 2 + μ'.val) := by
    have e1 := congrArg (· / (k + 1)) h
    simp only at e1
    have key : ∀ A m : ℕ, m < k + 1 → (A * (k + 1) + m) / (k + 1) = A := by
      intro A m hm
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hm, Nat.zero_add]
    rwa [key _ _ hl, key _ _ hl'] at e1
  have h2 : l.val = l'.val := by
    simp only at h
    rw [h1] at h; omega
  have hμ := μ.isLt
  have hμ' := μ'.isLt
  have : i = i' := Fin.ext (by omega)
  have : μ = μ' := Fin.ext (by omega)
  have : l = l' := Fin.ext h2
  subst_vars
  rfl

noncomputable def fresh (s : PathIndex j k → ℕ) : Finset (PathIndex j k) := by
  classical
  exact Finset.univ.filter (fun x => ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x)

theorem mem_fresh (s : PathIndex j k → ℕ) (x : PathIndex j k) :
    x ∈ fresh s ↔ ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x := by
  classical
  unfold fresh
  simp

theorem card_values (s : PathIndex j k → ℕ) : (rowValues s).card = (fresh s).card := by
  classical
  have himg : rowValues s = (fresh s).image s := by
    ext v
    simp only [rowValues, Finset.mem_image, Finset.mem_univ, true_and, mem_fresh]
    constructor
    · rintro ⟨x, rfl⟩
      have hex : ∃ p, ∃ y : PathIndex j k, y.pos = p ∧ s y = s x := ⟨x.pos, x, rfl, rfl⟩
      obtain ⟨z, hzp, hz⟩ := Nat.find_spec hex
      refine ⟨z, ?_, hz⟩
      intro y hy hyz
      have := Nat.find_min hex (hzp ▸ hy)
      exact this ⟨y, rfl, hyz.trans hz⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
  rw [himg]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  simp only [Finset.mem_coe, mem_fresh] at hx hy
  rcases Nat.lt_trichotomy x.pos y.pos with h | h | h
  · exact absurd hxy (hy x h)
  · exact pos_inj x y h
  · exact absurd hxy.symm (hx y h)

end P4CT

theorem solution (j k : ℕ) (s t : PathIndex j k → ℕ)
    (h : IsAdmissible j k s t) :
    ((rowValues s).card : ℤ) + (colValues t).card - (nonRookMoves s t).card -
        (visitedPairs s t).card ≤
      -((recycledNonRookMoves s t).card : ℤ) + 1 := by
  classical
  have hJ := P4CT.card_values s
  have hK : (colValues t).card = (P4CT.fresh t).card := P4CT.card_values t
  set Sf := P4CT.fresh s
  set Tf := P4CT.fresh t
  set Q := nonRookMoves s t
  set Q' := recycledNonRookMoves s t
  have hQ'Q : Q' ⊆ Q := Finset.filter_subset _ _
  have hΩ : (Sf ∪ Tf).card ≤ (visitedPairs s t).card := by
    apply Finset.card_le_card_of_injOn (fun x => (s x, t x))
    · intro x _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Sf, Tf, P4CT.mem_fresh] at hx hy
      rcases Nat.lt_trichotomy x.pos y.pos with h | h | h
      · rcases hy with hy | hy
        · exact absurd hxy.1 (hy x h)
        · exact absurd hxy.2 (hy x h)
      · exact P4CT.pos_inj x y h
      · rcases hx with hx | hx
        · exact absurd hxy.1.symm (hx y h)
        · exact absurd hxy.2.symm (hx y h)
  have horig : ∀ x ∈ (Sf ∩ Tf) \ (Q \ Q'), x.pos = 0 := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_inter, Sf, Tf, P4CT.mem_fresh] at hx
    obtain ⟨⟨hs, ht⟩, hnot⟩ := hx
    obtain ⟨i, μ, l⟩ := x
    have hμ := μ.isLt
    by_cases hl : l.val = 0
    · have hl0 : l = 0 := Fin.ext hl
      subst hl0
      by_cases hm : μ.val = 1
      · exfalso
        have hμ1 : μ = 1 := Fin.ext (by simp [hm])
        subst hμ1
        have := (h.1 i).2
        apply ht (i, 0, 0) _ this.symm
        simp [PathIndex.pos]
      · have hm0 : μ.val = 0 := by omega
        have hμ0 : μ = 0 := Fin.ext hm0
        subst hμ0
        by_cases hi : i.val = 0
        · simp [PathIndex.pos, hi]
        exfalso
        have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := i.isLt; omega⟩
        set i' : Fin (j' + 1) := ⟨i.val - 1, by omega⟩
        have hrot : finRotate (j' + 1) i' = i := by
          ext
          rw [coe_finRotate_of_ne_last]
          · simp only [i']; omega
          · intro hc
            have := congrArg Fin.val hc
            simp only [i', Fin.val_last] at this
            have := i.isLt
            omega
        have := (h.1 i').1
        rw [hrot] at this
        apply hs (i', 1, 0) _ this
        simp only [PathIndex.pos, i', Fin.val_zero, Fin.val_one, Nat.add_zero]
        apply Nat.mul_lt_mul_of_pos_right _ (by omega)
        omega
    · exfalso
      apply hnot
      have hprev : (PathIndex.prev (i, μ, l)).pos < PathIndex.pos (i, μ, l) := by
        simp only [PathIndex.prev, PathIndex.pos]
        omega
      refine ⟨?_, ?_⟩
      · simp only [Q, nonRookMoves, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.pos_of_ne_zero hl, hs _ hprev, ht _ hprev⟩
      · simp only [Q', recycledNonRookMoves, Finset.mem_filter, not_and, not_exists]
        intro _ y hy hor
        rcases hor with hor | hor
        · exact hs y hy hor
        · exact ht y hy hor
  have h1 : ((Sf ∩ Tf) \ (Q \ Q')).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact P4CT.pos_inj a b ((horig a ha).trans (horig b hb).symm)
  have h2 := Finset.card_le_card_sdiff_add_card (s := Sf ∩ Tf) (t := Q \ Q')
  have h3 := Finset.card_sdiff_add_card_eq_card hQ'Q
  have h4 := Finset.card_union_add_card_inter Sf Tf
  rw [hJ, hK]
  omega
