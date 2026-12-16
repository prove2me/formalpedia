-- Prove2me | solution 1 for Lu2026OA.lem_array
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:02:06.187474+00:00
-- url     : https://prove2.me/submissions/90501cbc-961f-491c-b687-80104bd2f092

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution {G : Type} [AddCommGroup G] [Fintype G] (D : Fin 4 → G → G) (w : G → G)
    (hD : IsDiffMatrix 4 D) (hw : IsAdder D w) :
    IsOA 3 6 (arrayOf D w) ∧
      (Odd (Fintype.card G) → ∃ cls : G × G × G → G × G, IsResolution (arrayOf D w) cls) := by
  classical
  obtain ⟨hwb, hA⟩ := hw
  have inj : ∀ h l : Fin 4, h ≠ l → ∀ j j' : G, D h j - D l j = D h j' - D l j' → j = j' :=
    fun h l hhl j j' e => (hD h l hhl).1 e
  have injA : ∀ h l : Fin 4, h ≠ l → ∀ j j' : G,
      withAdder D w h j - withAdder D w l j = withAdder D w h j' - withAdder D w l j' → j = j' :=
    fun h l hhl j j' e => (hA h l hhl).1 e
  have key3 : ∀ (r r' : G × G × G) (x y z : Fin 6), x < y → y < z →
      arrayOf D w r x = arrayOf D w r' x → arrayOf D w r y = arrayOf D w r' y →
      arrayOf D w r z = arrayOf D w r' z → r = r' := by
    rintro ⟨j, a, b⟩ ⟨j', a', b'⟩ x y z hxy hyz ex ey ez
    fin_cases x <;> fin_cases y <;> fin_cases z
    all_goals first
      | (exfalso; revert hxy; decide)
      | (exfalso; revert hyz; decide)
      | skip
    · change a - D 0 j = a' - D 0 j' at ex
      change a - D 1 j = a' - D 1 j' at ey
      change b + D 2 j = b' + D 2 j' at ez
      obtain rfl : j = j' := inj 1 0 (by decide) j j' (by linear_combination (norm := module) ex - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ey
      obtain rfl : b = b' := by linear_combination (norm := module) -ex + ey + ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change a - D 1 j = a' - D 1 j' at ey
      change b + D 3 j = b' + D 3 j' at ez
      obtain rfl : j = j' := inj 1 0 (by decide) j j' (by linear_combination (norm := module) ex - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ey
      obtain rfl : b = b' := by linear_combination (norm := module) -ex + ey + ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change a - D 1 j = a' - D 1 j' at ey
      change -a - b = -a' - b' at ez
      obtain rfl : j = j' := inj 1 0 (by decide) j j' (by linear_combination (norm := module) ex - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ey
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change a - D 1 j = a' - D 1 j' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := inj 1 0 (by decide) j j' (by linear_combination (norm := module) ex - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ey
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change b + D 2 j = b' + D 2 j' at ey
      change b + D 3 j = b' + D 3 j' at ez
      obtain rfl : j = j' := inj 3 2 (by decide) j j' (by linear_combination (norm := module) ez - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ex - ey + ez
      obtain rfl : b = b' := by linear_combination (norm := module) ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change b + D 2 j = b' + D 2 j' at ey
      change -a - b = -a' - b' at ez
      obtain rfl : j = j' := inj 2 0 (by decide) j j' (by linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change b + D 2 j = b' + D 2 j' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := injA 2 0 (by decide) j j' (by show (D 2 j + w j) - D 0 j = (D 2 j' + w j') - D 0 j'; linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change b + D 3 j = b' + D 3 j' at ey
      change -a - b = -a' - b' at ez
      obtain rfl : j = j' := inj 3 0 (by decide) j j' (by linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change b + D 3 j = b' + D 3 j' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := injA 3 0 (by decide) j j' (by show (D 3 j + w j) - D 0 j = (D 3 j' + w j') - D 0 j'; linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 0 j = a' - D 0 j' at ex
      change -a - b = -a' - b' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := hwb.1 (by linear_combination (norm := module) ez - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ex - ey + ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ey
      rfl
    · change a - D 1 j = a' - D 1 j' at ex
      change b + D 2 j = b' + D 2 j' at ey
      change b + D 3 j = b' + D 3 j' at ez
      obtain rfl : j = j' := inj 3 2 (by decide) j j' (by linear_combination (norm := module) ez - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ex - ey + ez
      obtain rfl : b = b' := by linear_combination (norm := module) ez
      rfl
    · change a - D 1 j = a' - D 1 j' at ex
      change b + D 2 j = b' + D 2 j' at ey
      change -a - b = -a' - b' at ez
      obtain rfl : j = j' := inj 2 1 (by decide) j j' (by linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 1 j = a' - D 1 j' at ex
      change b + D 2 j = b' + D 2 j' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := injA 2 1 (by decide) j j' (by show (D 2 j + w j) - D 1 j = (D 2 j' + w j') - D 1 j'; linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 1 j = a' - D 1 j' at ex
      change b + D 3 j = b' + D 3 j' at ey
      change -a - b = -a' - b' at ez
      obtain rfl : j = j' := inj 3 1 (by decide) j j' (by linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 1 j = a' - D 1 j' at ex
      change b + D 3 j = b' + D 3 j' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := injA 3 1 (by decide) j j' (by show (D 3 j + w j) - D 1 j = (D 3 j' + w j') - D 1 j'; linear_combination (norm := module) ex + ey + ez)
      obtain rfl : a = a' := by linear_combination (norm := module) -ey - ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ez
      rfl
    · change a - D 1 j = a' - D 1 j' at ex
      change -a - b = -a' - b' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := hwb.1 (by linear_combination (norm := module) ez - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) ex - ey + ez
      obtain rfl : b = b' := by linear_combination (norm := module) -ex - ey
      rfl
    · change b + D 2 j = b' + D 2 j' at ex
      change b + D 3 j = b' + D 3 j' at ey
      change -a - b = -a' - b' at ez
      obtain rfl : j = j' := inj 3 2 (by decide) j j' (by linear_combination (norm := module) ey - ex)
      obtain rfl : a = a' := by linear_combination (norm := module) -ex - ez
      obtain rfl : b = b' := by linear_combination (norm := module) ey
      rfl
    · change b + D 2 j = b' + D 2 j' at ex
      change b + D 3 j = b' + D 3 j' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := inj 3 2 (by decide) j j' (by linear_combination (norm := module) ey - ex)
      obtain rfl : a = a' := by linear_combination (norm := module) -ex - ez
      obtain rfl : b = b' := by linear_combination (norm := module) ey
      rfl
    · change b + D 2 j = b' + D 2 j' at ex
      change -a - b = -a' - b' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := hwb.1 (by linear_combination (norm := module) ez - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) -ex - ey
      obtain rfl : b = b' := by linear_combination (norm := module) ex - ey + ez
      rfl
    · change b + D 3 j = b' + D 3 j' at ex
      change -a - b = -a' - b' at ey
      change -a - b + w j = -a' - b' + w j' at ez
      obtain rfl : j = j' := hwb.1 (by linear_combination (norm := module) ez - ey)
      obtain rfl : a = a' := by linear_combination (norm := module) -ex - ey
      obtain rfl : b = b' := by linear_combination (norm := module) ex - ey + ez
      rfl
  have key : ∀ (r r' : G × G × G) (x y z : Fin 6), x ≠ y → y ≠ z → x ≠ z →
      arrayOf D w r x = arrayOf D w r' x → arrayOf D w r y = arrayOf D w r' y →
      arrayOf D w r z = arrayOf D w r' z → r = r' := by
    intro r r' x y z hxy hyz hxz ex ey ez
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxz with h3 | h3
    all_goals first
      | exact key3 r r' x y z h1 h2 ex ey ez
      | exact key3 r r' x z y h3 h2 ex ez ey
      | exact key3 r r' z x y h3 h1 ez ex ey
      | exact key3 r r' y x z h1 h3 ey ex ez
      | exact key3 r r' y z x h2 h3 ey ez ex
      | exact key3 r r' z y x h2 h1 ez ey ex
      | (exfalso; exact absurd (h1.trans h2) (not_lt.mpr h3.le))
      | (exfalso; exact absurd (h2.trans h1) (not_lt.mpr h3.le))
  refine ⟨?_, ?_⟩
  · intro c hc
    have hinj : Function.Injective (fun (r : G × G × G) (i : Fin 3) => arrayOf D w r (c i)) := by
      intro r r' e
      exact key r r' (c 0) (c 1) (c 2) (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
        (congrFun e 0) (congrFun e 1) (congrFun e 2)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    simp [Fintype.card_prod, Fintype.card_fun]
    ring
  · intro hodd
    have h2 : Function.Bijective (fun x : G => x + x) := by
      have hc : (Nat.card G).Coprime 2 := by
        rw [Nat.coprime_two_right, Nat.card_eq_fintype_card]; exact hodd
      have := Nat.Coprime.nsmul_right_bijective hc
      convert this using 1
      funext x; simp [two_nsmul]
    have res : ∀ (j0 β : G) (col : Fin 6),
        Function.Bijective (fun a : G => arrayOf D w (j0, a, a + β) col) := by
      intro j0 β col
      fin_cases col
      · convert (Equiv.subRight (D 0 j0)).bijective using 1
        funext a; rfl
      · convert (Equiv.subRight (D 1 j0)).bijective using 1
        funext a; rfl
      · convert (Equiv.addRight (β + D 2 j0)).bijective using 1
        funext a; (simp [arrayOf]) <;> abel
      · convert (Equiv.addRight (β + D 3 j0)).bijective using 1
        funext a; (simp [arrayOf]) <;> abel
      · convert ((Equiv.addRight (-β)).bijective.comp ((Equiv.neg G).bijective.comp h2)) using 1
        funext a; (simp [arrayOf]) <;> abel
      · convert ((Equiv.addRight (-β + w j0)).bijective.comp ((Equiv.neg G).bijective.comp h2)) using 1
        funext a; (simp [arrayOf]) <;> abel
    refine ⟨fun r => (r.1, r.2.2 - r.2.1), ?_⟩
    rintro ⟨j0, β⟩ col x
    obtain ⟨a, ha⟩ := (res j0 β col).2 x
    refine ⟨(j0, a, a + β), ⟨Prod.ext rfl (add_sub_cancel_left a β), ha⟩, ?_⟩
    rintro ⟨j, a', b'⟩ ⟨hc, hx⟩
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, hb⟩ := hc
    have hb' : b' = a' + β := by rw [← hb]; abel
    subst hb'
    have : a' = a := (res j β col).1 (hx.trans ha.symm)
    rw [this]


