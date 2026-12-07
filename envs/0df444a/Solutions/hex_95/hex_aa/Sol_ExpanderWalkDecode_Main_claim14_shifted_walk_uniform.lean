-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim14_shifted_walk_uniform
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:06:09.337875+00:00
-- url     : https://prove2.me/submissions/a168a38a-b98b-4599-afe1-2803f9dbd233

import Mathlib
import Definitions.hex_56.hex_ce.Def_ExpanderWalkDecode_Main_WideWalk

set_option autoImplicit false
open Fin.NatCast

namespace C14Lib
open ExpanderWalkDecode.Main

variable {m s k : ℕ}

theorem sum_inj (p : Fin k → Fin s) (hp : Function.Injective p) (c : Fin k → Fin m → ZMod 2)
    (F : (Fin k → Fin m → ZMod 2) → ℝ) :
    (Fintype.card (Fin k → Fin m → ZMod 2) : ℝ) *
        ∑ b : Inner m s, F (fun i => b (p i) + c i)
      = (Fintype.card (Inner m s) : ℝ) * ∑ y, F y := by
  classical
  let e : (Fin k → Fin m → ZMod 2) → Inner m s := fun y => Function.extend p y 0
  have he : ∀ y i, e y (p i) = y i := fun y i => hp.extend_apply y 0 i
  have step : ∀ y0 : Fin k → Fin m → ZMod 2,
      ∑ b : Inner m s, F (fun i => b (p i) + c i)
        = ∑ b : Inner m s, F (fun i => b (p i) + y0 i + c i) := by
    intro y0
    refine (Fintype.sum_equiv (Equiv.addRight (e y0)) _ _ ?_).symm
    intro b
    congr 1; funext i
    simp only [Equiv.coe_addRight, Pi.add_apply, he]
  calc (Fintype.card (Fin k → Fin m → ZMod 2) : ℝ) * ∑ b : Inner m s, F (fun i => b (p i) + c i)
      = ∑ y0 : Fin k → Fin m → ZMod 2, ∑ b : Inner m s, F (fun i => b (p i) + c i) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ∑ y0 : Fin k → Fin m → ZMod 2, ∑ b : Inner m s, F (fun i => b (p i) + y0 i + c i) :=
        Finset.sum_congr rfl (fun y0 _ => step y0)
    _ = ∑ b : Inner m s, ∑ y0 : Fin k → Fin m → ZMod 2, F (fun i => b (p i) + y0 i + c i) :=
        Finset.sum_comm
    _ = ∑ b : Inner m s, ∑ y : Fin k → Fin m → ZMod 2, F y := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        refine Fintype.sum_equiv
          (Equiv.addRight (fun i => c i) |>.trans (Equiv.addLeft (fun i => b (p i)))) _ _ ?_
        intro y0
        congr 1; funext i
        simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.coe_addLeft, Pi.add_apply]
        abel
    _ = (Fintype.card (Inner m s) : ℝ) * ∑ y, F y := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem avg_inj {J : Type} [Fintype J] [Nonempty J] (p : Fin k → Fin s)
    (hp : Function.Injective p) (c : J → Fin k → Fin m → ZMod 2)
    (F : (Fin k → Fin m → ZMod 2) → ℝ) :
    (avg fun bj : Inner m s × J => F (fun i => bj.1 (p i) + c bj.2 i)) = avg F := by
  unfold avg
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_prod, smul_eq_mul, smul_eq_mul]
  have hY : (0 : ℝ) < Fintype.card (Fin k → Fin m → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card (Inner m s) := by exact_mod_cast Fintype.card_pos
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have h : ∀ j : J, ∑ b : Inner m s, F (fun i => b (p i) + c j i)
      = (Fintype.card (Inner m s) : ℝ) * (∑ y, F y) / Fintype.card (Fin k → Fin m → ZMod 2) := by
    intro j
    rw [← sum_inj p hp (c j) F]; field_simp
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  field_simp

theorem shift_add (x y : Inner m s) : shift (x + y) = shift x + shift y := rfl
theorem shiftInv_add (x y : Inner m s) : shiftInv (x + y) = shiftInv x + shiftInv y := rfl

theorem shift_iter (i : ℕ) (b : Inner m s) :
    shift^[i] b = fun j => b ((finRotate s)^[i] j) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j; rw [Function.iterate_succ_apply]; rfl

theorem shiftInv_iter (i : ℕ) (b : Inner m s) :
    shiftInv^[i] b = fun j => b ((finRotate s).symm^[i] j) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j; rw [Function.iterate_succ_apply]; rfl

theorem bseq_split {q kk : ℕ} (u : Fin q → Inner m s) (b : Inner m s) (js : Fin kk → Fin q)
    (i : ℕ) : bseq u b js i = shift^[i] b + bseq u 0 js i := by
  induction i with
  | zero => simp [bseq]
  | succ i ih =>
    simp only [bseq]
    rw [ih, Function.iterate_succ_apply', add_assoc, shift_add]

theorem rbseq_split {q kk : ℕ} (u : Fin q → Inner m s) (b : Inner m s) (js : Fin kk → Fin q)
    (i : ℕ) : rbseq u b js i = shiftInv^[i] b + rbseq u 0 js i := by
  induction i with
  | zero => simp [rbseq]
  | succ i ih =>
    simp only [rbseq]
    rw [ih, Function.iterate_succ_apply', shiftInv_add, add_assoc]

theorem hat_add (hs : 0 < s) (x y : Inner m s) : hat (x + y) = hat x + hat y := by
  simp only [hat, dif_pos hs]; rfl

theorem rot_iter (n i : ℕ) : (finRotate (n + 1))^[i] 0 = (i : Fin (n + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, finRotate_apply]; push_cast; ring

theorem rotInv_iter (n i : ℕ) : (finRotate (n + 1)).symm^[i] 0 = -(i : Fin (n + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Equiv.symm_apply_eq, finRotate_apply]
    push_cast; abel

end C14Lib

open ExpanderWalkDecode.Main C14Lib in
theorem solution {m s q : ℕ} (u : Fin q → Inner m s) (hs : 0 < s) (hq : 0 < q)
    (k : ℕ) (hk : k ≤ s) (F : (Fin k → Fin m → ZMod 2) → ℝ) :
    (avg fun bj : Inner m s × (Fin k → Fin q) => F fun i => hat (bseq u bj.1 bj.2 i)) = avg F ∧
    (avg fun bj : Inner m s × (Fin k → Fin q) => F fun i => hat (rbseq u bj.1 bj.2 (k - 1 - i)))
      = avg F := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcast : ∀ a b : ℕ, a < n + 1 → b < n + 1 → ((a : Fin (n + 1)) = b) → a = b := by
    intro a b ha hb h
    have := congrArg Fin.val h
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  have hz : (⟨0, hs⟩ : Fin (n + 1)) = 0 := rfl
  constructor
  · have hp : Function.Injective (fun i : Fin k => ((i : ℕ) : Fin (n + 1))) := by
      intro a b h
      exact Fin.ext (hcast _ _ (by omega) (by omega) h)
    rw [← avg_inj (fun i : Fin k => ((i : ℕ) : Fin (n + 1))) hp
      (fun js i => hat (bseq u 0 js i)) F]
    congr 1; funext bj; congr 1; funext i
    rw [bseq_split, hat_add hs, shift_iter]
    simp only [hat, dif_pos hs, hz, rot_iter]
  · have hp : Function.Injective (fun i : Fin k => -(((k - 1 - i : ℕ)) : Fin (n + 1))) := by
      intro a b h
      have h2 := hcast _ _ (by omega) (by omega) (neg_injective h)
      exact Fin.ext (by omega)
    rw [← avg_inj (fun i : Fin k => -(((k - 1 - i : ℕ)) : Fin (n + 1))) hp
      (fun js i => hat (rbseq u 0 js (k - 1 - i))) F]
    congr 1; funext bj; congr 1; funext i
    rw [rbseq_split, hat_add hs, shiftInv_iter]
    simp only [hat, dif_pos hs, hz, rotInv_iter]
