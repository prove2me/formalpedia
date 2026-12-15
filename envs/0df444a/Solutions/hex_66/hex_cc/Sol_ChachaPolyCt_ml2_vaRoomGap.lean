-- Prove2me | solution 1 for ChachaPolyCt.ml2_vaRoomGap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T23:01:21.877949+00:00
-- url     : https://prove2.me/submissions/0d3cfee6-73fd-41d4-a023-262a2ba4b62a

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
section
section
/-!
# q812 level 2: `ml2_vaRoomGap` and `ml2_vaRoomStep`

`vaRoomStep`: the new ranges are appended to the intervals. `vaRoomGap`: a first-fit pigeonhole on
intervals: try the lowest candidate base; if an interval meets it, move past that interval (to the
next page boundary) and drop it.
-/

open ChachaPolyCt Arm64

set_option linter.unusedVariables false

namespace Q812L2P

/-! ## Lists of intervals -/

theorem sum_erase (iv : Nat × Nat) : ∀ (l : List (Nat × Nat)), iv ∈ l →
    (l.map Prod.snd).sum = iv.2 + ((l.erase iv).map Prod.snd).sum
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : x = iv
    · subst hx; simp
    · have hm : iv ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.erase_cons_tail (by simpa using hx)]
      simp only [List.map_cons, List.sum_cons]
      rw [sum_erase iv l hm]; omega

theorem len_mul_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.mul_le_mul h1 h2

/-! ## First fit -/

theorem align_up (x : Nat) : ∃ A, A % 4096 = 0 ∧ x ≤ A ∧ A ≤ x + 4095 :=
  ⟨(x + 4095) / 4096 * 4096, by omega, by omega, by omega⟩

theorem first_fit (size : Nat) (hs : 0 < size) :
    ∀ (n : Nat) (ivs : List (Nat × Nat)), ivs.length ≤ n → ∀ lo hi : Nat, lo % 4096 = 0 →
      lo + (ivs.map Prod.snd).sum + (ivs.length + 1) * (size + 4096) ≤ hi →
      ∃ base, base % 4096 = 0 ∧ lo ≤ base ∧ base + size ≤ hi ∧
        ∀ iv ∈ ivs, iv.1 + iv.2 ≤ base ∨ base + size ≤ iv.1 := by
  intro n
  induction n with
  | zero =>
    intro ivs hl lo hi hlo hb
    have : ivs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add, Nat.one_mul] at hb
    exact ⟨lo, hlo, Nat.le_refl _, by omega, by simp⟩
  | succ n ih =>
    intro ivs hl lo hi hlo hb
    have hX : size + 4096 ≤ (ivs.length + 1) * (size + 4096) := by
      have := Nat.mul_le_mul_right (size + 4096) (show 1 ≤ ivs.length + 1 by omega)
      simpa using this
    by_cases hc : ∃ iv ∈ ivs, ¬ (iv.1 + iv.2 ≤ lo ∨ lo + size ≤ iv.1)
    · obtain ⟨iv, hiv, hn⟩ := hc
      have hsum := sum_erase iv ivs hiv
      have hlen := List.length_erase_of_mem hiv
      have hmemE : ∀ x ∈ ivs, x ≠ iv → x ∈ ivs.erase iv := fun x hx hxe =>
        (List.mem_erase_of_ne hxe).2 hx
      obtain ⟨E, hE⟩ : ∃ E, ivs.erase iv = E := ⟨_, rfl⟩
      rw [hE] at hsum hlen hmemE
      obtain ⟨A, a1, a2, a3⟩ := align_up (iv.1 + iv.2)
      have hlen1 : 1 ≤ ivs.length := List.length_pos_of_mem hiv
      have hmul : (ivs.length + 1) * (size + 4096) =
          (E.length + 1) * (size + 4096) + (size + 4096) := by
        rw [hlen, Nat.succ_mul, Nat.sub_add_cancel hlen1]
      have hn' : iv.1 < lo + size ∧ lo < iv.1 + iv.2 := by
        constructor <;> refine Nat.lt_of_not_le fun h => hn ?_
        · exact Or.inr h
        · exact Or.inl h
      have hle : A + (E.map Prod.snd).sum +
          (E.length + 1) * (size + 4096) ≤ hi := by
        clear hn hmemE hE ih hiv hl
        omega
      obtain ⟨base, b1, b2, b3, b4⟩ := ih E (by omega)
        A hi a1 hle
      refine ⟨base, b1, by omega, b3, fun x hx => ?_⟩
      by_cases hxe : x = iv
      · subst hxe; left; omega
      · exact b4 x (hmemE x hx hxe)
    · refine ⟨lo, hlo, Nat.le_refl _, by omega, fun iv hiv => ?_⟩
      exact Classical.byContradiction fun h => hc ⟨iv, hiv, h⟩

/-! ## `canMap` from per-byte unmappedness -/

theorem allPerm_of {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (addr : BitVec 64), (∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) →
      m.allPerm p addr n = true
  | 0, _, _ => by simp [Mem.allPerm]
  | n + 1, addr, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of n _ fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      BitVec.add_comm (BitVec.ofNat 64 1)] at *
    simpa [BitVec.ofNat_add, Nat.add_comm] using this

end Q812L2P

open Q812L2P

/-! ## The two statements -/

theorem ChachaPolyCt.ml2_vaRoomGap_dev :
    ∀ (m : Arm64.Memory) (k B size : Nat), VaRoom m (k + 1) B →
      0 < size → size % 4096 = 0 → size ≤ B →
      ∃ base, Arm64.ValidMmapAddr m base size := by
  intro m k B size hv hs ha hB
  obtain ⟨I, T, ⟨ivs, hl, hsum, hcov⟩, hb⟩ := hv
  have hm1 : (ivs.length + 1) * (size + 4096) ≤ (I + (k + 1) + 1) * (B + 8192) :=
    len_mul_le (by omega) (by omega)
  obtain ⟨base, b1, b2, b3, b4⟩ := first_fit size hs ivs.length ivs (Nat.le_refl _) 65536 (2 ^ 48)
    (by decide) (by omega)
  have hbt : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨BitVec.ofNat 64 base, hs, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [PAGE_SIZE] using ha
  · rw [hbt]; simpa [MMAP_MIN_ADDR] using b2
  · rw [hbt]; simpa [PAGE_SIZE] using b1
  · rw [hbt]; simpa [USER_VA_LIMIT] using b3
  · unfold Mem.canMap
    refine allPerm_of size _ fun i hi => ?_
    have hat : (BitVec.ofNat 64 base + BitVec.ofNat 64 i).toNat = base + i := by
      rw [BitVec.toNat_add, hbt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    cases hp : m.perm (BitVec.ofNat 64 base + BitVec.ofNat 64 i) with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨iv, hiv, h1, h2⟩ := hcov _ (by rw [hat]; omega) (by rw [hp]; rfl)
      rw [hat] at h1 h2
      rcases b4 iv hiv with h | h <;> omega

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ (m : Arm64.Memory) (k B size : Nat), VaRoom m (k + 1) B →
      0 < size → size % 4096 = 0 → size ≤ B →
      ∃ base, Arm64.ValidMmapAddr m base size := by
  apply ChachaPolyCt.ml2_vaRoomGap_dev <;> assumption

end
