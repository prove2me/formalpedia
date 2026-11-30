-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.local_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:47:18.875711+00:00
-- url     : https://prove2.me/submissions/4a492422-c0a1-41fb-8749-39acc3d5afc1

import Definitions.hex_e2.hex_f7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_Transducer
import Definitions.hex_a6.hex_5c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_ZipTransducer
import Definitions.hex_3a.hex_6c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_Degree
import Definitions.hex_91.hex_98.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_Fold
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_b2.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_KernelFacts
import Definitions.hex_ec.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_KernelTransducer
import Definitions.hex_e3.hex_2d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_KernelZipTransducer
import Definitions.hex_27.hex_94.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_NormalForm
import Definitions.hex_03.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_ResourceFacts
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_33.hex_5f.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_TapeLemmas
import Definitions.hex_91.hex_43.Def_RamanujanLiftTower136_Tower_Computation
import Definitions.hex_52.hex_44.Def_RLT136_LibB
import Definitions.hex_b8.hex_bb.Def_RLT136_LibE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring



namespace RamanujanLiftTower136.Tower.LA
open Turing.MultiTapeTM

def wval : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * wval w

def zm (K : ℕ) (x : ZMod (2^K)) : List Bool := bits K x.val

def trTW : Transducer Bool Bool where
  q₀ := true
  step q a := if q && a then (true, [true]) else (false, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def trDZ : Transducer Bool Bool where
  q₀ := false
  step q a := if q then (true, [a]) else if a then (false, []) else (true, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def trTL : Transducer Bool Bool where
  q₀ := false
  step q a := if q then (true, [a]) else (true, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def trHD : Transducer Bool Bool where
  q₀ := false
  step q a := if q then (true, []) else (true, [a])
  final q := if q then [] else [false]
  length_step_le := by decide
  length_final_le := by decide

def trAPP : Transducer Bool Unit where
  q₀ := ()
  step _ a := ((), [a])
  final _ := [true, true]
  length_step_le := by decide
  length_final_le := by decide

def trSHL : Transducer Bool Bool where
  q₀ := false
  step q a := (a, [q])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def trSHR : Transducer Bool Bool where
  q₀ := false
  step q a := if q then (true, [a]) else (true, [])
  final q := if q then [false] else []
  length_step_le := by decide
  length_final_le := by decide

def trConst (c : ℤ) : Transducer Bool (Fin (c.natAbs.size + 2)) where
  q₀ := 0
  step i _ := (if h : (i : ℕ) + 1 < c.natAbs.size + 2 then ⟨i + 1, h⟩ else i,
    [c.testBit i])
  final _ := []
  length_step_le := by intro q a; simp
  length_final_le := by intro q; simp

def tw (w : List Bool) : List Bool := trTW.run trTW.q₀ w
def dz (w : List Bool) : List Bool := trDZ.run trDZ.q₀ w
def tl (w : List Bool) : List Bool := trTL.run trTL.q₀ w
def hdB (w : List Bool) : List Bool := trHD.run trHD.q₀ w
def app2 (w : List Bool) : List Bool := trAPP.run trAPP.q₀ w
def shl (w : List Bool) : List Bool := trSHL.run trSHL.q₀ w
def shr (w : List Bool) : List Bool := trSHR.run trSHR.q₀ w
def constW (c : ℤ) (w : List Bool) : List Bool := (trConst c).run (trConst c).q₀ w

def zAdd : ZipTransducer Bool where
  q₀ := false
  step c x := match x with
    | (some a, ob) =>
      let b := ob.getD false
      ((a && b) || (a && c) || (b && c), [xor (xor a b) c])
    | (none, _) => (c, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zSub : ZipTransducer Bool where
  q₀ := false
  step c x := match x with
    | (some a, ob) =>
      let b := ob.getD false
      ((!a && (b || c)) || (a && b && c), [xor (xor a b) c])
    | (none, _) => (c, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zTake : ZipTransducer Unit where
  q₀ := ()
  step _ x := match x with
    | (some _, some b) => ((), [b])
    | _ => ((), [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zFit : ZipTransducer Unit where
  q₀ := ()
  step _ x := match x with
    | (some _, ob) => ((), [ob.getD false])
    | (none, _) => ((), [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zDrop : ZipTransducer Unit where
  q₀ := ()
  step _ x := match x with
    | (none, some b) => ((), [b])
    | _ => ((), [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zBitAt : ZipTransducer Bool where
  q₀ := false
  step d x := match x with
    | (none, some b) => if d then (true, []) else (true, [b])
    | _ => (d, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zMask : ZipTransducer (Option Bool) where
  q₀ := none
  step q x := match q, x with
    | none, (some r, some b) => (some r, [r && b])
    | none, (some r, none) => (some r, [])
    | none, (none, some b) => (some false, [false])
    | none, (none, none) => (none, [])
    | some r, (_, some b) => (some r, [r && b])
    | some r, (_, none) => (some r, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def zSgn : ZipTransducer (Option (Bool × Bool)) where
  q₀ := none
  step q x :=
    let st : Bool × Bool := q.getD (x.1.getD false, false)
    match x.2 with
    | some a => (some (st.1, st.2 || a), [if st.1 && st.2 then !a else a])
    | none => (some st, [])
  final _ := []
  length_step_le := by decide
  length_final_le := by decide

def addZ (u v : List Bool) : List Bool := zAdd.run zAdd.q₀ u v
def subZ (u v : List Bool) : List Bool := zSub.run zSub.q₀ u v
def takeZ (u v : List Bool) : List Bool := zTake.run zTake.q₀ u v
def fitZ (u v : List Bool) : List Bool := zFit.run zFit.q₀ u v
def dropZ (u v : List Bool) : List Bool := zDrop.run zDrop.q₀ u v
def bitAtZ (u v : List Bool) : List Bool := zBitAt.run zBitAt.q₀ u v
def maskZ (r v : List Bool) : List Bool := zMask.run zMask.q₀ r v
def sgnZ (s v : List Bool) : List Bool := zSgn.run zSgn.q₀ s v

abbrev St := List Bool × List Bool × List Bool × List Bool

def henselStep (c : ℤ) (s : St) : St :=
  (addZ s.1 (maskZ s.2.1 s.2.2.1),
   shr (addZ s.2.1 (maskZ s.2.1 (addZ (addZ (shl s.1) (constW c s.1)) s.2.2.1))),
   shl s.2.2.1, s.2.2.2)

def hensel (c c₀ : ℤ) (T : List Bool) : List Bool :=
  (T.foldl (fun s _ => henselStep c s) (constW 0 T, constW c₀ T, constW 1 T, T)).1

def divStep (s : St) : St :=
  (shr (subZ s.1 (maskZ s.1 s.2.2.2)), addZ s.2.1 (maskZ s.1 s.2.2.1), shl s.2.2.1, s.2.2.2)

def divW (u v : List Bool) : List Bool :=
  (u.foldl (fun s _ => divStep s) (u, constW 0 u, constW 1 u, v)).2.1

def mulStep (s : St) : St :=
  (addZ s.1 (maskZ s.2.2.1 s.2.1), shl s.2.1, shr s.2.2.1, s.2.2.2)

def mulW (u v : List Bool) : List Bool :=
  (u.foldl (fun s _ => mulStep s) (constW 0 u, u, fitZ u v, u)).1

def lin (T : List Bool) : List (ℤ × List Bool) → List Bool
  | [] => constW 0 T
  | (c, w) :: l => addZ (mulW (constW c T) w) (lin T l)

def restAfter : ℕ → List Bool → List Bool
  | 0, R => R
  | k + 1, R =>
    let R' := tl (restAfter k R)
    dropZ (tw R') (dz R')

def fieldW (T R : List Bool) (k : ℕ) : List Bool :=
  let R' := tl (restAfter k R)
  sgnZ (hdB (restAfter k R)) (fitZ T (takeZ (tw R') (dz R')))

def templ (w : List Bool) : List Bool := app2 (app2 (app2 (app2 (tw w))))

def fieldsPart (w : List Bool) : List Bool := dropZ (tw w) (dz w)

def tWord (w : List Bool) : List Bool := fitZ (templ w) (takeZ (tw w) (dz w))

def mWord (w : List Bool) (s : ℕ) : List Bool := fieldW (templ w) (fieldsPart w) s

def lmWord (w : List Bool) : List Bool := hdB (restAfter 8 (fieldsPart w))

def negZ (w : List Bool) : List Bool := subZ (constW 0 w) w

section
variable (w : List Bool)

def alphaW : List Bool := hensel 3 (-2) (templ w)
def zetaW : List Bool := hensel 1 2 (templ w)

def sqrtW : List Bool := addZ (shl (alphaW w)) (constW 3 (templ w))

def reW : List Bool := addZ
  (lin (templ w) [(12, mWord w 0), (6, mWord w 1), (15, mWord w 4), (33, mWord w 5), (-51, mWord w 7)])
  (mulW (lin (templ w) [(6, mWord w 1), (3, mWord w 4), (9, mWord w 5), (-6, mWord w 6), (-3, mWord w 7)])
    (sqrtW w))
def imIW : List Bool := addZ
  (lin (templ w) [(30, mWord w 2), (66, mWord w 3), (6, mWord w 6), (3, mWord w 7)])
  (mulW (lin (templ w) [(6, mWord w 2), (18, mWord w 3), (3, mWord w 7)]) (sqrtW w))
def imJW : List Bool := addZ
  (lin (templ w) [(15, mWord w 4), (33, mWord w 5), (17, mWord w 7)])
  (mulW (lin (templ w) [(3, mWord w 4), (9, mWord w 5), (2, mWord w 6), (1, mWord w 7)]) (sqrtW w))
def imKW : List Bool := addZ
  (lin (templ w) [(2, mWord w 6), (1, mWord w 7)])
  (mulW (lin (templ w) [(1, mWord w 7)]) (sqrtW w))

def g00W : List Bool :=
  addZ (subZ (subZ (reW w) (imIW w)) (negZ (imJW w)))
    (mulW (negZ (imKW w)) (addZ (constW 1 (templ w)) (shl (zetaW w))))
def g01W : List Bool :=
  addZ (addZ (mulW (negZ (imIW w)) (addZ (constW 1 (templ w)) (zetaW w))) (shl (imJW w)))
    (mulW (negZ (imKW w)) (subZ (zetaW w) (constW 1 (templ w))))
def g10W : List Bool :=
  subZ (subZ (mulW (negZ (imIW w)) (zetaW w)) (shl (imJW w)))
    (mulW (negZ (imKW w)) (addZ (zetaW w) (constW 2 (templ w))))
def g11W : List Bool :=
  subZ (addZ (subZ (reW w) (negZ (imIW w))) (negZ (imJW w)))
    (mulW (negZ (imKW w)) (addZ (shl (zetaW w)) (constW 1 (templ w))))

def numW : List Bool := addZ (mulW (shl (g00W w)) (tWord w)) (g01W w)
def denW : List Bool := addZ (mulW (shl (shl (g10W w))) (tWord w)) (shl (g11W w))

def resW : List Bool := divW (shr (shr (shr (numW w)))) (shr (shr (shr (denW w))))

end

def laAlgo (w : List Bool) : List Bool :=
  if (lmWord w).headD false then bitAtZ (tw w) (resW w) else takeZ (tw w) (resW w)

noncomputable section Spec
variable (n t : ℕ) (m : Fin 8 → ℤ)

def zr : ZMod (2^(n+8)) := 2 * PadicInt.toZModPow (n+8) alpha + 3
def zz : ZMod (2^(n+8)) := PadicInt.toZModPow (n+8) zeta

def sRe : ZMod (2^(n+8)) :=
  ((12*m 0 + 6*m 1 + 15*m 4 + 33*m 5 - 51*m 7 : ℤ) : ZMod (2^(n+8))) +
  ((6*m 1 + 3*m 4 + 9*m 5 - 6*m 6 - 3*m 7 : ℤ) : ZMod (2^(n+8))) * zr n
def sI : ZMod (2^(n+8)) :=
  ((30*m 2 + 66*m 3 + 6*m 6 + 3*m 7 : ℤ) : ZMod (2^(n+8))) +
  ((6*m 2 + 18*m 3 + 3*m 7 : ℤ) : ZMod (2^(n+8))) * zr n
def sJ : ZMod (2^(n+8)) :=
  ((15*m 4 + 33*m 5 + 17*m 7 : ℤ) : ZMod (2^(n+8))) +
  ((3*m 4 + 9*m 5 + 2*m 6 + m 7 : ℤ) : ZMod (2^(n+8))) * zr n
def sK : ZMod (2^(n+8)) :=
  ((2*m 6 + m 7 : ℤ) : ZMod (2^(n+8))) + ((m 7 : ℤ) : ZMod (2^(n+8))) * zr n

def sG00 : ZMod (2^(n+8)) :=
  sRe n m - sI n m + sJ n m - sK n m * (1 + 2 * zz n)
def sG01 : ZMod (2^(n+8)) :=
  -sI n m * (1 + zz n) + 2 * sJ n m - sK n m * (zz n - 1)
def sG10 : ZMod (2^(n+8)) :=
  -sI n m * zz n - 2 * sJ n m + sK n m * (zz n + 2)
def sG11 : ZMod (2^(n+8)) :=
  sRe n m + sI n m - sJ n m + sK n m * (2 * zz n + 1)

def sNum : ZMod (2^(n+8)) := 2 * sG00 n m * t + sG01 n m
def sDen : ZMod (2^(n+8)) := 4 * sG10 n m * t + 2 * sG11 n m

def specA : ZMod (2^(n+1)) :=
  (((sNum n t m).val / 8 : ℕ) : ZMod (2^(n+1))) * (((sDen n t m).val / 8 : ℕ) : ZMod (2^(n+1)))⁻¹

def specAnswer (lm : Bool) : List Bool :=
  if lm then [decide ((specA n t m).val / 2^n % 2 = 1)] else bits n (specA n t m).val

end Spec

end RamanujanLiftTower136.Tower.LA


namespace RamanujanLiftTower136.Tower.LA
open Turing.MultiTapeTM

theorem sb1_wval_cons (b : Bool) (w : List Bool) : wval (b :: w) = b.toNat + 2 * wval w := rfl

theorem sb1_wval_lt (w : List Bool) : wval w < 2 ^ w.length := by
  induction w with
  | nil => simp [wval]
  | cons b w ih =>
    rw [sb1_wval_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem sb1_bits_succ (n x : ℕ) : bits (n+1) x = decide (x % 2 = 1) :: bits n (x / 2) := by
  simp only [bits, List.ofFn_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
    Nat.div_div_eq_div_mul]

theorem sb1_bits_zero (x : ℕ) : bits 0 x = [] := by simp [bits]

theorem sb1_wval_bits_mod (n x : ℕ) : wval (bits n x) = x % 2 ^ n := by
  induction n generalizing x with
  | zero => simp [sb1_bits_zero, wval]; omega
  | succ n ih =>
    rw [sb1_bits_succ, sb1_wval_cons, ih, pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem wval_bits (w x : ℕ) (hx : x < 2^w) : wval (bits w x) = x := by
  rw [sb1_wval_bits_mod, Nat.mod_eq_of_lt hx]

theorem sb1_bits_wval (w : List Bool) : bits w.length (wval w) = w := by
  induction w with
  | nil => simp [sb1_bits_zero]
  | cons b w ih =>
    rw [List.length_cons, sb1_bits_succ, sb1_wval_cons]
    have h1 : (b.toNat + 2 * wval w) / 2 = wval w := by cases b <;> simp <;> omega
    rw [h1, ih]
    cases b <;> simp

theorem zm_length (K : ℕ) (x : ZMod (2^K)) : (zm K x).length = K := by simp [zm, bits]

theorem sb1_wval_zm (K : ℕ) (a : ZMod (2^K)) : wval (zm K a) = a.val :=
  wval_bits _ _ (ZMod.val_lt a)

theorem sb1_eq_zm {K : ℕ} {w : List Bool} {a : ZMod (2^K)} (hl : w.length = K)
    (hv : ((wval w : ℕ) : ZMod (2^K)) = a) : w = zm K a := by
  subst hl
  have : a.val = wval w := by rw [← hv, ZMod.val_natCast, Nat.mod_eq_of_lt (sb1_wval_lt w)]
  rw [zm, this, sb1_bits_wval]

theorem sb1_eq_zm' {K : ℕ} {w : List Bool} {A : ℤ} {a : ZMod (2^K)} (hl : w.length = K)
    (hm : ((wval w : ℕ) : ℤ) ≡ A [ZMOD 2^K]) (ha : ((A : ℤ) : ZMod (2^K)) = a) : w = zm K a := by
  apply sb1_eq_zm hl
  rw [← ha]
  have := (ZMod.intCast_eq_intCast_iff ((wval w : ℕ) : ℤ) A (2^K)).2 (by push_cast; exact hm)
  simpa using this

theorem sb1_cast_zm (K : ℕ) (a : ZMod (2^K)) : (((wval (zm K a) : ℕ) : ℤ) : ZMod (2^K)) = a := by
  rw [sb1_wval_zm]; simp

theorem sb1_step {n : ℕ} {o W A B : ℤ} (h : W ≡ A [ZMOD 2^n]) (hB : o + 2*A = B) :
    o + 2*W ≡ B [ZMOD 2^(n+1)] := by
  rw [← hB, pow_succ']
  exact (h.mul_left' (c := 2)).add_left o

theorem sb1_zm_zero (a : ZMod (2^0)) : zm 0 a = [] := by simp [zm, sb1_bits_zero]

theorem sb1_zm_succ (n : ℕ) (a : ZMod (2^(n+1))) :
    zm (n+1) a = decide (a.val % 2 = 1) :: bits n (a.val / 2) := by
  rw [zm, sb1_bits_succ]

theorem sb1_add_run (c : Bool) (u v : List Bool) (h : u.length = v.length) :
    (zAdd.run c u v).length = u.length ∧
    ((wval (zAdd.run c u v) : ℕ) : ℤ) ≡ wval u + wval v + c.toNat [ZMOD 2^u.length] := by
  induction u generalizing c v with
  | nil =>
    cases v with
    | nil => simp [zAdd, Int.modEq_one]
    | cons => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨h1, h2⟩ := ih ((a && b) || (a && c) || (b && c)) v h
      have hs : zAdd.step c (some a, some b) =
          ((a && b) || (a && c) || (b && c), [xor (xor a b) c]) := rfl
      rw [ZipTransducer.run_cons_cons, hs]
      refine ⟨by simp [h1], ?_⟩
      simp only [List.singleton_append, sb1_wval_cons, List.length_cons, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      apply sb1_step h2
      cases a <;> cases b <;> cases c <;> simp <;> ring

theorem sb1_sub_run (c : Bool) (u v : List Bool) (h : u.length = v.length) :
    (zSub.run c u v).length = u.length ∧
    ((wval (zSub.run c u v) : ℕ) : ℤ) ≡ wval u - wval v - c.toNat [ZMOD 2^u.length] := by
  induction u generalizing c v with
  | nil =>
    cases v with
    | nil => simp [zSub, Int.modEq_one]
    | cons => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨h1, h2⟩ := ih ((!a && (b || c)) || (a && b && c)) v h
      have hs : zSub.step c (some a, some b) =
          ((!a && (b || c)) || (a && b && c), [xor (xor a b) c]) := rfl
      rw [ZipTransducer.run_cons_cons, hs]
      refine ⟨by simp [h1], ?_⟩
      simp only [List.singleton_append, sb1_wval_cons, List.length_cons, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      apply sb1_step h2
      cases a <;> cases b <;> cases c <;> simp <;> ring

theorem addZ_zm (K : ℕ) (a b : ZMod (2^K)) : addZ (zm K a) (zm K b) = zm K (a + b) := by
  obtain ⟨h1, h2⟩ := sb1_add_run false (zm K a) (zm K b) (by simp [zm_length])
  rw [zm_length] at h1 h2
  refine sb1_eq_zm' h1 h2 ?_
  push_cast; simp [sb1_wval_zm]

theorem subZ_zm (K : ℕ) (a b : ZMod (2^K)) : subZ (zm K a) (zm K b) = zm K (a - b) := by
  obtain ⟨h1, h2⟩ := sb1_sub_run false (zm K a) (zm K b) (by simp [zm_length])
  rw [zm_length] at h1 h2
  refine sb1_eq_zm' h1 h2 ?_
  push_cast; simp [sb1_wval_zm]

theorem sb1_shl_run (q : Bool) (w : List Bool) :
    (trSHL.run q w).length = w.length ∧
    ((wval (trSHL.run q w) : ℕ) : ℤ) ≡ q.toNat + 2 * wval w [ZMOD 2^w.length] := by
  induction w generalizing q with
  | nil => simp [trSHL, Int.modEq_one]
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := ih a
    have hs : trSHL.step q a = (a, [q]) := rfl
    rw [Transducer.run_cons, hs]
    refine ⟨by simp [h1], ?_⟩
    simp only [List.singleton_append, sb1_wval_cons, List.length_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    apply sb1_step h2
    ring

theorem shl_zm (K : ℕ) (a : ZMod (2^K)) : shl (zm K a) = zm K (2 * a) := by
  obtain ⟨h1, h2⟩ := sb1_shl_run false (zm K a)
  rw [zm_length] at h1 h2
  refine sb1_eq_zm' h1 h2 ?_
  push_cast; simp [sb1_wval_zm]

theorem sb1_shr_true (w : List Bool) : trSHR.run true w = w ++ [false] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [Transducer.run_cons]; exact congrArg (a :: ·) ih

theorem sb1_wval_append_false (w : List Bool) : wval (w ++ [false]) = wval w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [sb1_wval_cons, ih]

theorem shr_zm (K : ℕ) (a : ZMod (2^K)) : shr (zm K a) = zm K ((a.val / 2 : ℕ) : ZMod (2^K)) := by
  cases K with
  | zero => rw [sb1_zm_zero, sb1_zm_zero]; rfl
  | succ n =>
    have hz := sb1_zm_succ n a
    have hs : shr (zm (n+1) a) = bits n (a.val / 2) ++ [false] := by
      rw [shr, hz, Transducer.run_cons]; exact sb1_shr_true _
    rw [hs]
    apply sb1_eq_zm (by simp [bits])
    rw [sb1_wval_append_false, sb1_wval_bits_mod]
    have : a.val / 2 < 2 ^ n := by
      have h3 : a.val < 2 ^ n * 2 := by rw [← pow_succ]; exact ZMod.val_lt a
      omega
    rw [Nat.mod_eq_of_lt this]

theorem sb1_testBit_stable (c : ℤ) (j : ℕ) (hj : c.natAbs.size ≤ j) :
    c.testBit j = decide (c < 0) := by
  have hlt := Nat.lt_size_self c.natAbs
  have h2 : 2 ^ c.natAbs.size ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  cases c with
  | ofNat m =>
    change m < 2 ^ m.size at hlt
    change 2 ^ m.size ≤ 2 ^ j at h2
    show m.testBit j = _
    rw [Nat.testBit_eq_false_of_lt (by omega)]; simp
  | negSucc m =>
    change m + 1 < 2 ^ (m+1).size at hlt
    change 2 ^ (m+1).size ≤ 2 ^ j at h2
    show (!m.testBit j) = _
    rw [Nat.testBit_eq_false_of_lt (by omega)]; simp [Int.negSucc_lt_zero]

theorem sb1_const_run (c : ℤ) (w : List Bool) (i : Fin (c.natAbs.size + 2)) :
    (trConst c).run i w = List.ofFn (fun j : Fin w.length => c.testBit (i.val + j.val)) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    have hs : (trConst c).step i a = (if h : (i : ℕ) + 1 < c.natAbs.size + 2 then ⟨i + 1, h⟩ else i,
        [c.testBit i]) := rfl
    rw [Transducer.run_cons, List.length_cons, List.ofFn_succ, hs]
    simp only [Fin.val_zero, add_zero, List.singleton_append, Fin.val_succ]
    congr 1
    split_ifs with h
    · rw [ih]; congr 1; funext j; congr 1; simp; omega
    · rw [ih]; congr 1; funext j
      rw [sb1_testBit_stable c _ (by omega), sb1_testBit_stable c _ (by omega)]

theorem sb1_wval_map_not (w : List Bool) : wval (w.map not) + wval w + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons, sb1_wval_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem sb1_const_val (c : ℤ) (K : ℕ) :
    ((wval (List.ofFn (fun j : Fin K => c.testBit j.val)) : ℕ) : ℤ) ≡ c [ZMOD 2^K] := by
  cases c with
  | ofNat m =>
    have : List.ofFn (fun j : Fin K => (Int.ofNat m).testBit j.val) = bits K m := by
      simp only [bits]; congr 1; funext j; exact Nat.testBit_eq_decide_div_mod_eq
    rw [this, sb1_wval_bits_mod]
    push_cast
    exact Int.mod_modEq _ _
  | negSucc m =>
    have : List.ofFn (fun j : Fin K => (Int.negSucc m).testBit j.val) = (bits K m).map not := by
      simp only [bits, List.map_ofFn]; congr 1; funext j
      show (!m.testBit j) = _
      rw [Nat.testBit_eq_decide_div_mod_eq]; rfl
    rw [this]
    have h := sb1_wval_map_not (bits K m)
    rw [sb1_wval_bits_mod] at h
    have hl : (bits K m).length = K := by simp [bits]
    rw [hl] at h
    have h' : ((wval ((bits K m).map not) : ℕ) : ℤ) = 2^K - 1 - ((m : ℤ) % 2^K) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      push_cast at this; linarith
    rw [h', Int.negSucc_eq, Int.ModEq]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [Int.emod_def (m : ℤ)]
    have : (2:ℤ)^K - 1 - ((m:ℤ) - 2^K * ((m:ℤ) / 2^K)) - (-((m:ℤ) + 1)) =
        2^K * ((m:ℤ) / 2^K + 1) := by ring
    rw [this]; simp

theorem constW_eq (c : ℤ) (w : List Bool) : constW c w = zm w.length (c : ZMod (2^w.length)) := by
  have h : constW c w = List.ofFn (fun j : Fin w.length => c.testBit j.val) := by
    rw [constW, sb1_const_run]; simp [trConst]
  rw [h]
  exact sb1_eq_zm' (by simp) (sb1_const_val c w.length) rfl

theorem sb1_constW_zm (c : ℤ) (K : ℕ) (x : ZMod (2^K)) :
    constW c (zm K x) = zm K (c : ZMod (2^K)) := by
  have := constW_eq c (zm K x)
  rw [zm_length] at this
  exact this

theorem sb1_fit_nil (v : List Bool) : zFit.run () [] v = [] := by
  induction v with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons b v ih => rw [ZipTransducer.run_nil_cons]; exact ih

theorem sb1_fit_run (u v : List Bool) :
    (zFit.run () u v).length = u.length ∧
    ((wval (zFit.run () u v) : ℕ) : ℤ) ≡ wval v [ZMOD 2^u.length] := by
  induction u generalizing v with
  | nil => rw [sb1_fit_nil]; simp [Int.modEq_one]
  | cons a u ih =>
    cases v with
    | nil =>
      obtain ⟨h1, h2⟩ := ih []
      have hs : zFit.step () (some a, none) = ((), [false]) := rfl
      rw [ZipTransducer.run_cons_nil, hs]
      refine ⟨by simp [h1], ?_⟩
      simp only [List.singleton_append, sb1_wval_cons, List.length_cons, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      apply sb1_step h2
      simp [wval]
    | cons b v =>
      obtain ⟨h1, h2⟩ := ih v
      have hs : zFit.step () (some a, some b) = ((), [b]) := rfl
      rw [ZipTransducer.run_cons_cons, hs]
      refine ⟨by simp [h1], ?_⟩
      simp only [List.singleton_append, sb1_wval_cons, List.length_cons, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      apply sb1_step h2
      ring

theorem fitZ_eq (T v : List Bool) : fitZ T v = zm T.length (wval v : ZMod (2^T.length)) := by
  obtain ⟨h1, h2⟩ := sb1_fit_run T v
  exact sb1_eq_zm' h1 h2 (by simp)

theorem sb1_mask_some (r : Bool) (u v : List Bool) (h : u.length = v.length) :
    zMask.run (some r) u v = v.map (r && ·) := by
  induction v generalizing u with
  | nil => cases u with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons => simp at h
  | cons b v ih => cases u with
    | nil => simp at h
    | cons a u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hs : zMask.step (some r) (some a, some b) = (some r, [r && b]) := rfl
      rw [ZipTransducer.run_cons_cons, hs, ih u h]; rfl

theorem sb1_wval_map_and (r : Bool) (w : List Bool) :
    wval (w.map (r && ·)) = if r then wval w else 0 := by
  induction w with
  | nil => cases r <;> rfl
  | cons b w ih => cases r <;> simp_all [sb1_wval_cons]

theorem maskZ_zm (K : ℕ) (a b : ZMod (2^K)) :
    maskZ (zm K a) (zm K b) = zm K (if a.val % 2 = 1 then b else 0) := by
  cases K with
  | zero => rw [sb1_zm_zero, sb1_zm_zero, sb1_zm_zero, maskZ, ZipTransducer.run_nil_nil]; rfl
  | succ n =>
    have hb := sb1_zm_succ n b
    have hl : (bits n (a.val / 2)).length = (bits n (b.val / 2)).length := by simp [bits]
    have hm : maskZ (zm (n+1) a) (zm (n+1) b) =
        (zm (n+1) b).map (decide (a.val % 2 = 1) && ·) := by
      rw [maskZ, sb1_zm_succ n a, hb, ZipTransducer.run_cons_cons]
      have hs : zMask.step zMask.q₀ (some (decide (a.val % 2 = 1)), some (decide (b.val % 2 = 1)))
          = (some (decide (a.val % 2 = 1)),
             [decide (a.val % 2 = 1) && decide (b.val % 2 = 1)]) := rfl
      rw [hs, sb1_mask_some _ _ _ hl]; rfl
    rw [hm]
    apply sb1_eq_zm (by simp [zm_length])
    rw [sb1_wval_map_and]
    by_cases h : a.val % 2 = 1 <;> simp [h, sb1_wval_zm]

theorem sb1_sgn_nil (q : Option (Bool × Bool)) (u : List Bool) : zSgn.run q u [] = [] := by
  induction u generalizing q with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons a u ih => rw [ZipTransducer.run_cons_nil]; exact ih _

theorem sb1_sgn_run (s seen : Bool) (v : List Bool) :
    (zSgn.run (some (s, seen)) [] v).length = v.length ∧
    ((wval (zSgn.run (some (s, seen)) [] v) : ℕ) : ℤ) ≡
      (if s then (if seen then -1 - (wval v : ℤ) else -(wval v : ℤ)) else (wval v : ℤ))
      [ZMOD 2^v.length] := by
  induction v generalizing seen with
  | nil => simp [zSgn, Int.modEq_one]
  | cons a v ih =>
    obtain ⟨h1, h2⟩ := ih (seen || a)
    have hs : zSgn.step (some (s, seen)) (none, some a) =
        (some (s, seen || a), [if s && seen then !a else a]) := rfl
    rw [ZipTransducer.run_nil_cons, hs]
    refine ⟨by simp [h1], ?_⟩
    simp only [List.singleton_append, sb1_wval_cons, List.length_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    apply sb1_step h2
    cases s <;> cases seen <;> cases a <;> simp <;> ring

theorem sgnZ_zm (K : ℕ) (s : Bool) (a : ZMod (2^K)) :
    sgnZ [s] (zm K a) = zm K (if s then -a else a) := by
  cases K with
  | zero =>
    rw [sb1_zm_zero, sb1_zm_zero, sgnZ, ZipTransducer.run_cons_nil, sb1_sgn_nil]; rfl
  | succ n =>
    have hz := sb1_zm_succ n a
    set d := decide (a.val % 2 = 1)
    have hs : zSgn.step zSgn.q₀ (some s, some d) = (some (s, d), [d]) := by
      simp [zSgn]
    have he : sgnZ [s] (zm (n+1) a) = d :: zSgn.run (some (s, d)) [] (bits n (a.val / 2)) := by
      rw [sgnZ, hz, ZipTransducer.run_cons_cons, hs]; rfl
    rw [he]
    obtain ⟨h1, h2⟩ := sb1_sgn_run s d (bits n (a.val / 2))
    have hl : (bits n (a.val / 2)).length = n := by simp [bits]
    rw [hl] at h1 h2
    refine sb1_eq_zm' (A := if s then -((a.val : ℕ) : ℤ) else ((a.val : ℕ) : ℤ))
      (by simp [h1]) ?_ ?_
    · rw [sb1_wval_cons]
      push_cast
      apply sb1_step h2
      have hv : (a.val : ℤ) = d.toNat + 2 * (wval (bits n (a.val / 2)) : ℤ) := by
        have := sb1_wval_zm (n+1) a
        rw [hz, sb1_wval_cons] at this
        exact_mod_cast this.symm
      rw [hv]
      cases s <;> cases d <;> simp <;> ring
    · cases s <;> simp

theorem sb1_foldl_const {α β : Type*} (g : α → α) (s : α) (l : List β) :
    l.foldl (fun s _ => g s) s = g^[l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

theorem sb1_natCast_val_of_le {K x : ℕ} (a : ZMod (2^K)) (h : x ≤ a.val) :
    ((x : ℕ) : ZMod (2^K)).val = x := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt h (ZMod.val_lt a))]

theorem mulW_zm (K : ℕ) (a b : ZMod (2^K)) : mulW (zm K a) (zm K b) = zm K (a * b) := by
  have key : ∀ k ≤ K, mulStep^[k] (constW 0 (zm K a), zm K a, fitZ (zm K a) (zm K b), zm K a) =
      (zm K (a * ((b.val % 2^k : ℕ) : ZMod (2^K))), zm K (2^k * a),
        zm K ((b.val / 2^k : ℕ) : ZMod (2^K)), zm K a) := by
    intro k hk
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, sb1_constW_zm, fitZ_eq, zm_length, sb1_wval_zm]
      simp [Nat.mod_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [mulStep]
      rw [maskZ_zm, addZ_zm, shl_zm, shr_zm,
        sb1_natCast_val_of_le b (Nat.div_le_self _ _), Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2
      · rw [Nat.mod_pow_succ]
        rcases Nat.mod_two_eq_zero_or_one (b.val / 2^k) with h | h <;> simp [h] <;> ring
      · ring
  rw [mulW, sb1_foldl_const, zm_length, key K le_rfl,
    Nat.mod_eq_of_lt (ZMod.val_lt b), ZMod.natCast_zmod_val]

def sb1_par {K : ℕ} (hK : K ≠ 0) : ZMod (2^K) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 hK) (ZMod 2)

theorem sb1_par_val {K : ℕ} (hK : K ≠ 0) (x : ZMod (2^K)) : sb1_par hK x = (x.val : ZMod 2) := by
  rw [sb1_par, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem sb1_two_dvd_iff {K : ℕ} (hK : K ≠ 0) (x : ZMod (2^K)) :
    2 ∣ x.val ↔ sb1_par hK x = 0 := by
  rw [sb1_par_val, ZMod.natCast_eq_zero_iff]

theorem sb1_par_odd {K : ℕ} (hK : K ≠ 0) (x : ZMod (2^K)) (h : x.val % 2 = 1) :
    sb1_par hK x = 1 := by
  rw [sb1_par_val, ← ZMod.natCast_mod, h]; simp

theorem sb1_par_even {K : ℕ} (hK : K ≠ 0) (x : ZMod (2^K)) (h : ¬ x.val % 2 = 1) :
    sb1_par hK x = 0 := by
  rw [← sb1_two_dvd_iff]; omega

theorem sb1_half {K : ℕ} (y : ZMod (2^K)) (h : 2 ∣ y.val) :
    y = 2 * ((y.val / 2 : ℕ) : ZMod (2^K)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mul_div_cancel' h]
  push_cast; ring

theorem sb1_dvd_of_pow_mul {K k : ℕ} (hk : k < K) (y : ZMod (2^K))
    (h : (2 : ZMod (2^K))^k * y = 0) : 2 ∣ y.val := by
  have h1 : ((2^k * y.val : ℕ) : ZMod (2^K)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : 2^(k+1) ∣ 2^k * y.val := (pow_dvd_pow 2 hk).trans h1
  rw [pow_succ] at h2
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h2

theorem sb1_pow_self (K : ℕ) : (2 : ZMod (2^K))^K = 0 := by
  have := ZMod.natCast_self (2^K)
  push_cast at this; exact this

theorem divW_zm (K : ℕ) (a b : ZMod (2^K)) (hb : b.val % 2 = 1) :
    divW (zm K a) (zm K b) = zm K (a * b⁻¹) := by
  have key : ∀ k ≤ K, ∃ r q : ZMod (2^K),
      divStep^[k] (zm K a, constW 0 (zm K a), constW 1 (zm K a), zm K b) =
        (zm K r, zm K q, zm K (2^k), zm K b) ∧ 2^k * r = a - q * b := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨a, 0, ?_, by ring⟩
      rw [Function.iterate_zero_apply, sb1_constW_zm, sb1_constW_zm]; simp
    | succ k ih =>
      obtain ⟨r, q, h1, h2⟩ := ih (by omega)
      have hK : K ≠ 0 := by omega
      rw [Function.iterate_succ_apply', h1]
      simp only [divStep]
      rw [maskZ_zm, subZ_zm, shr_zm, maskZ_zm, addZ_zm, shl_zm]
      set r1 := r - (if r.val % 2 = 1 then b else 0) with hr1
      have hev : 2 ∣ r1.val := by
        rw [sb1_two_dvd_iff hK, hr1]
        by_cases hp : r.val % 2 = 1
        · simp only [hp, if_true, map_sub, sb1_par_odd hK _ hp, sb1_par_odd hK _ hb]; ring
        · simp only [hp, if_false, sub_zero]; exact sb1_par_even hK _ hp
      refine ⟨_, _, by rw [← pow_succ'], ?_⟩
      have := sb1_half r1 hev
      rw [pow_succ, mul_assoc, ← this, hr1]
      by_cases hp : r.val % 2 = 1 <;> simp only [hp, if_true, if_false] <;>
        linear_combination h2
  obtain ⟨r, q, h1, h2⟩ := key K le_rfl
  rw [divW, sb1_foldl_const, zm_length, h1]
  simp only
  congr 1
  have hu : b * b⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one b.val
      (Nat.Coprime.pow_right K (Nat.coprime_two_right.2 (Nat.odd_iff.2 hb)))
    rwa [ZMod.natCast_zmod_val] at this
  rw [sb1_pow_self, zero_mul] at h2
  linear_combination b⁻¹ * h2 - q * hu

theorem sb1_two_zmod2 : (2 : ZMod 2) = 0 := rfl

theorem sb1_hensel_step {K k : ℕ} (hk : k < K) (c c₀ : ℤ)
    (hc : ((c : ℤ) : ZMod 2) = 1) (hc0 : ((c₀ : ℤ) : ZMod 2) = 0)
    (ρ x R : ZMod (2^K))
    (hρ : ρ^2 + (c : ZMod (2^K)) * ρ + (c₀ : ZMod (2^K)) = 0) (hρ2 : ∃ δ, ρ = 2 * δ)
    (h2 : 2^k * R = x^2 + c * x + c₀) (h3 : k = 0 → x = 0) (h4 : 1 ≤ k → ∃ δ, ρ = x + 2^k * δ)
    (e : ZMod (2^K)) (he : e = if R.val % 2 = 1 then 1 else 0) :
    let R' : ZMod (2^K) := (((R + e * (2 * x + c + 2^k)).val / 2 : ℕ) : ZMod (2^K))
    2^(k+1) * R' = (x + 2^k * e)^2 + c * (x + 2^k * e) + c₀ ∧
      ∃ δ, ρ = (x + 2^k * e) + 2^(k+1) * δ := by
  intro R'
  have hK : K ≠ 0 := by omega
  have hee : e * e = e := by rw [he]; split_ifs <;> simp
  have hpe : sb1_par hK R = sb1_par hK e := by
    by_cases hp : R.val % 2 = 1
    · rw [sb1_par_odd hK _ hp]; simp [he, hp]
    · rw [sb1_par_even hK _ hp]; simp [he, hp]
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  ·
    subst hk0
    have hx := h3 rfl
    subst hx
    have hR : R = c₀ := by simpa using h2
    have he0 : e = 0 := by
      rw [he]; split_ifs with hp
      · exfalso
        have := sb1_par_odd hK _ hp
        rw [hR, map_intCast, hc0] at this
        exact absurd this (by decide)
      · rfl
    subst he0
    have hev : 2 ∣ (R + 0 * (2 * 0 + c + 2^0)).val := by
      rw [sb1_two_dvd_iff hK]; simp [hR, hc0]
    have hh := sb1_half _ hev
    refine ⟨?_, ?_⟩
    · show 2^(0+1) * R' = _
      rw [pow_one, ← hh, hR]; ring
    · obtain ⟨δ, hδ⟩ := hρ2
      exact ⟨δ, by rw [hδ]; ring⟩
  · have hev : 2 ∣ (R + e * (2 * x + c + 2^k)).val := by
      rw [sb1_two_dvd_iff hK]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, hc, sb1_two_zmod2,
        zero_pow (Nat.pos_iff_ne_zero.1 hk1), hpe]
      generalize sb1_par hK e = t
      generalize sb1_par hK x = u
      revert t u; decide
    have hh : R + e * (2 * x + c + 2^k) = 2 * R' := sb1_half _ hev
    have hfx : 2^(k+1) * R' = (x + 2^k * e)^2 + c * (x + 2^k * e) + c₀ := by
      linear_combination -(2:ZMod (2^K))^k * hh + h2 - ((2:ZMod (2^K))^k)^2 * hee
    refine ⟨hfx, ?_⟩
    obtain ⟨δ, hδ⟩ := h4 hk1
    have hz : (2:ZMod (2^K))^k * (2 * R' + (δ - e) * (2 * (x + 2^k * e) + c + 2^k * (δ - e))) = 0 := by
      linear_combination hfx + hρ - (ρ + x + 2^k * δ + c) * hδ
    have hd := sb1_dvd_of_pow_mul hk _ hz
    rw [sb1_two_dvd_iff hK] at hd
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, hc, sb1_two_zmod2,
      zero_pow (Nat.pos_iff_ne_zero.1 hk1), map_sub] at hd
    have hd2 : sb1_par hK (δ - e) = 0 := by
      rw [map_sub]
      generalize sb1_par hK e = t at hd
      generalize sb1_par hK δ = u at hd
      generalize sb1_par hK x = v at hd
      generalize sb1_par hK R' = w at hd
      revert t u v w; decide
    rw [← sb1_two_dvd_iff hK] at hd2
    have hh2 := sb1_half _ hd2
    exact ⟨(((δ - e).val / 2 : ℕ) : ZMod (2^K)), by linear_combination hδ + (2:ZMod (2^K))^k * hh2⟩

theorem sb1_hensel (c c₀ : ℤ) (T : List Bool) (ρ : ZMod (2^T.length))
    (hc : ((c : ℤ) : ZMod 2) = 1) (hc0 : ((c₀ : ℤ) : ZMod 2) = 0)
    (hρ : ρ^2 + (c : ZMod (2^T.length)) * ρ + (c₀ : ZMod (2^T.length)) = 0)
    (hρ2 : ∃ δ, ρ = 2 * δ) : hensel c c₀ T = zm T.length ρ := by
  have key : ∀ k ≤ T.length, ∃ x R : ZMod (2^T.length),
      (henselStep c)^[k] (constW 0 T, constW c₀ T, constW 1 T, T) =
        (zm T.length x, zm T.length R, zm T.length (2^k), T) ∧
      2^k * R = x^2 + c * x + c₀ ∧ (k = 0 → x = 0) ∧ (1 ≤ k → ∃ δ, ρ = x + 2^k * δ) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, c₀, ?_, by ring, fun _ => rfl, by omega⟩
      rw [Function.iterate_zero_apply, constW_eq, constW_eq, constW_eq]; simp
    | succ k ih =>
      obtain ⟨x, R, h1, h2, h3, h4⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', h1]
      simp only [henselStep, maskZ_zm, addZ_zm, shl_zm, sb1_constW_zm, shr_zm]
      set e : ZMod (2^T.length) := if R.val % 2 = 1 then 1 else 0 with he
      have hx' : (if R.val % 2 = 1 then (2:ZMod (2^T.length))^k else 0) = 2^k * e := by
        rw [he]; split_ifs <;> simp
      have hR' : (if R.val % 2 = 1 then 2 * x + (c : ZMod (2^T.length)) + 2^k else 0) =
          e * (2 * x + c + 2^k) := by
        rw [he]; split_ifs <;> simp
      rw [hx', hR']
      obtain ⟨hA, hB⟩ := sb1_hensel_step (by omega) c c₀ hc hc0 ρ x R hρ hρ2 h2 h3 h4 e he
      refine ⟨_, _, ?_, hA, by omega, fun _ => hB⟩
      rw [← pow_succ']
  obtain ⟨x, R, h1, h2, h3, h4⟩ := key T.length le_rfl
  rw [hensel, sb1_foldl_const, h1]
  simp only
  congr 1
  rcases Nat.eq_zero_or_pos T.length with h0 | h0
  · have : Subsingleton (ZMod (2^T.length)) := by
      rw [h0]; exact inferInstanceAs (Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  · obtain ⟨δ, hδ⟩ := h4 h0
    rw [hδ, sb1_pow_self]; ring

theorem hensel_alpha (T : List Bool) :
    hensel 3 (-2) T = zm T.length (PadicInt.toZModPow T.length alpha) := by
  apply sb1_hensel 3 (-2) T _ (by decide) (by decide)
  · have := congrArg (PadicInt.toZModPow T.length) alpha_spec.1
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at this
    push_cast; linear_combination this
  · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 alpha_spec.2
    exact ⟨PadicInt.toZModPow T.length d, by rw [hd, map_mul, map_ofNat]⟩

theorem hensel_zeta (T : List Bool) :
    hensel 1 2 T = zm T.length (PadicInt.toZModPow T.length zeta) := by
  apply sb1_hensel 1 2 T _ (by decide) (by decide)
  · have := congrArg (PadicInt.toZModPow T.length) zeta_spec.1
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at this
    push_cast; linear_combination this
  · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 zeta_spec.2
    exact ⟨PadicInt.toZModPow T.length d, by rw [hd, map_mul, map_ofNat]⟩

end RamanujanLiftTower136.Tower.LA


namespace RamanujanLiftTower136.Tower.LA
open Turing.MultiTapeTM

set_option linter.unusedSimpArgs false

theorem sb2_tw_false (w : List Bool) : trTW.run false w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Transducer.run_cons]; exact ih

theorem sb2_tw (n : ℕ) (r : List Bool) : tw (List.replicate n true ++ false :: r) = List.replicate n true := by
  unfold tw
  induction n with
  | zero => exact sb2_tw_false r
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Transducer.run_cons]
    exact congrArg (true :: ·) ih

theorem sb2_dz_true (w : List Bool) : trDZ.run true w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Transducer.run_cons]; exact congrArg (a :: ·) ih

theorem sb2_dz (n : ℕ) (r : List Bool) : dz (List.replicate n true ++ false :: r) = r := by
  unfold dz
  induction n with
  | zero => rw [List.replicate_zero, List.nil_append, Transducer.run_cons]; exact sb2_dz_true r
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Transducer.run_cons]
    exact ih

theorem sb2_tl_true (w : List Bool) : trTL.run true w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Transducer.run_cons]; exact congrArg (a :: ·) ih

theorem sb2_tl (a : Bool) (w : List Bool) : tl (a :: w) = w := by
  unfold tl; rw [Transducer.run_cons]; exact sb2_tl_true w

theorem sb2_hd_true (w : List Bool) : trHD.run true w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Transducer.run_cons]; exact ih

theorem sb2_hdB (a : Bool) (w : List Bool) : hdB (a :: w) = [a] := by
  unfold hdB; rw [Transducer.run_cons]; exact congrArg (a :: ·) (sb2_hd_true w)

theorem sb2_app2 (w : List Bool) : app2 w = w ++ [true, true] := by
  unfold app2
  induction w with
  | nil => rfl
  | cons a w ih => rw [Transducer.run_cons]; exact congrArg (a :: ·) ih

theorem sb2_takeZ (u v : List Bool) : takeZ u v = v.take u.length := by
  unfold takeZ
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ih => rw [ZipTransducer.run_nil_cons]; exact ih
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      show [] ++ zTake.run zTake.q₀ u [] = _
      rw [ih]; simp
    | cons b v => rw [ZipTransducer.run_cons_cons]; exact congrArg (b :: ·) (ih v)

theorem sb2_dropZ (u v : List Bool) : dropZ u v = v.drop u.length := by
  unfold dropZ
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ih => rw [ZipTransducer.run_nil_cons]; exact congrArg (b :: ·) ih
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      show [] ++ zDrop.run zDrop.q₀ u [] = _
      rw [ih]; simp
    | cons b v => rw [ZipTransducer.run_cons_cons]; exact ih v

theorem sb2_bitAt_true (v : List Bool) : zBitAt.run true [] v = [] := by
  induction v with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons b v ih => rw [ZipTransducer.run_nil_cons]; exact ih

theorem sb2_bitAt_nil (d : Bool) (u : List Bool) : zBitAt.run d u [] = [] := by
  induction u generalizing d with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons a u ih => rw [ZipTransducer.run_cons_nil]; exact ih d

theorem sb2_bitAtZ (u v : List Bool) : bitAtZ u v = (v.drop u.length).take 1 := by
  unfold bitAtZ
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v => rw [ZipTransducer.run_nil_cons]; exact congrArg (b :: ·) (sb2_bitAt_true v)
  | cons a u ih =>
    cases v with
    | nil => rw [sb2_bitAt_nil]; rfl
    | cons b v => rw [ZipTransducer.run_cons_cons]; exact ih v

theorem sb2_bits_length (w x : ℕ) : (bits w x).length = w := by simp [bits]

theorem sb2_take_bits (n K x : ℕ) (h : n ≤ K) : (bits K x).take n = bits n x := by
  apply List.ext_getElem
  · simp [bits, h]
  · intro i h1 h2
    simp [bits]

theorem sb2_bitAt_bits (n K x : ℕ) (h : n < K) :
    ((bits K x).drop n).take 1 = [decide (x / 2^n % 2 = 1)] := by
  apply List.ext_getElem
  · simp [bits]; omega
  · intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this
    simp [bits]

theorem sb2_bit_mod (x i j : ℕ) (h : i < j) : x % 2^j / 2^i % 2 = x / 2^i % 2 := by
  have := Nat.testBit_mod_two_pow x j i
  simp only [Nat.testBit_eq_decide_div_mod_eq, h, decide_true, Bool.true_and] at this
  have h1 := Nat.mod_two_eq_zero_or_one (x % 2^j / 2^i)
  have h2 := Nat.mod_two_eq_zero_or_one (x / 2^i)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

theorem sb2_bits_mod (n x : ℕ) : bits n (x % 2^(n+1)) = bits n x := by
  unfold bits
  congr 1
  funext i
  rw [sb2_bit_mod _ _ _ (by omega)]

theorem sb2_constW (c : ℤ) {w : List Bool} {K : ℕ} (h : w.length = K) :
    constW c w = zm K (c : ZMod (2^K)) := by
  subst h; exact constW_eq c w

theorem sb2_fitZ {T : List Bool} {K : ℕ} (h : T.length = K) (v : List Bool) :
    fitZ T v = zm K (wval v : ZMod (2^K)) := by
  subst h; exact fitZ_eq T v

theorem sb2_negZ (K : ℕ) (a : ZMod (2^K)) : negZ (zm K a) = zm K (-a) := by
  unfold negZ
  rw [sb2_constW 0 (zm_length K a), subZ_zm]
  simp

theorem sb2_shr3 (K : ℕ) (a : ZMod (2^K)) :
    shr (shr (shr (zm K a))) = zm K ((a.val / 8 : ℕ) : ZMod (2^K)) := by
  have ha := ZMod.val_lt a
  rw [shr_zm, shr_zm, shr_zm]
  have h1 : ((a.val / 2 : ℕ) : ZMod (2^K)).val = a.val / 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  have h2 : ((a.val / 2 / 2 : ℕ) : ZMod (2^K)).val = a.val / 2 / 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [h2]
  congr 2
  omega

theorem sb2_intCode_split (x : ℤ) (r : List Bool) :
    intCode x ++ r = decide (x < 0) ::
      (List.replicate (bitLength x.natAbs) true ++ false :: (bits (bitLength x.natAbs) x.natAbs ++ r)) := by
  simp [intCode, natCode]

theorem sb2_step (x : ℤ) (r : List Bool) :
    dropZ (tw (tl (intCode x ++ r))) (dz (tl (intCode x ++ r))) = r := by
  rw [sb2_intCode_split, sb2_tl, sb2_tw, sb2_dz, sb2_dropZ]
  simp [sb2_bits_length]

theorem sb2_restAfter (L : List ℤ) (r : List Bool) (k : ℕ) (hk : k ≤ L.length) :
    restAfter k ((L.map intCode).flatten ++ r) = ((L.drop k).map intCode).flatten ++ r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [restAfter]
    rw [ih (by omega), List.drop_eq_getElem_cons (by omega)]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    exact sb2_step _ _

theorem sb2_natAbs_lt (x : ℤ) : x.natAbs < 2 ^ bitLength x.natAbs :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem sb2_fieldW (L : List ℤ) (r T : List Bool) {K : ℕ} (hT : T.length = K) (k : ℕ)
    (hk : k < L.length) :
    fieldW T ((L.map intCode).flatten ++ r) k = zm K (L[k] : ZMod (2^K)) := by
  unfold fieldW
  simp only
  rw [sb2_restAfter L r k (by omega), List.drop_eq_getElem_cons hk]
  simp only [List.map_cons, List.flatten_cons, List.append_assoc]
  generalize L[k] = x
  rw [sb2_intCode_split, sb2_tl, sb2_tw, sb2_dz, sb2_hdB, sb2_takeZ, List.length_replicate,
    List.take_left' (sb2_bits_length _ _), sb2_fitZ hT, wval_bits _ _ (sb2_natAbs_lt x),
    sgnZ_zm]
  congr 1
  have h1 : ((x.natAbs : ℕ) : ZMod (2^K)) = ((|x| : ℤ) : ZMod (2^K)) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
  rw [h1]
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx]
  · simp [hx, abs_of_nonneg (not_lt.mp hx)]

section Query
variable (q : CoordinateQuery)

theorem sb2_enc_split : encodeCoordinateQuery q =
    List.replicate q.n true ++ false :: (bits q.n q.t.val ++
      (((List.ofFn q.m).map intCode).flatten ++ [q.liftMode])) := by
  simp [encodeCoordinateQuery]

theorem sb2_tw_enc : tw (encodeCoordinateQuery q) = List.replicate q.n true := by
  rw [sb2_enc_split, sb2_tw]

theorem sb2_dz_enc : dz (encodeCoordinateQuery q) = bits q.n q.t.val ++
      (((List.ofFn q.m).map intCode).flatten ++ [q.liftMode]) := by
  rw [sb2_enc_split, sb2_dz]

theorem sb2_templ_len : (templ (encodeCoordinateQuery q)).length = q.n + 8 := by
  simp [templ, sb2_app2, sb2_tw_enc]

theorem sb2_fieldsPart : fieldsPart (encodeCoordinateQuery q) =
    ((List.ofFn q.m).map intCode).flatten ++ [q.liftMode] := by
  rw [fieldsPart, sb2_tw_enc, sb2_dz_enc, sb2_dropZ, List.length_replicate,
    List.drop_left' (sb2_bits_length _ _)]

theorem sb2_tWord : tWord (encodeCoordinateQuery q) = zm (q.n + 8) (q.t.val : ZMod (2^(q.n+8))) := by
  rw [tWord, sb2_tw_enc, sb2_dz_enc, sb2_takeZ, List.length_replicate,
    List.take_left' (sb2_bits_length _ _), sb2_fitZ (sb2_templ_len q),
    wval_bits _ _ (ZMod.val_lt q.t)]

theorem sb2_mWord (i : Fin 8) :
    mWord (encodeCoordinateQuery q) i.val = zm (q.n + 8) (q.m i : ZMod (2^(q.n+8))) := by
  rw [mWord, sb2_fieldsPart, sb2_fieldW _ _ _ (sb2_templ_len q) i.val (by simp),
    List.getElem_ofFn]

theorem sb2_lmWord : lmWord (encodeCoordinateQuery q) = [q.liftMode] := by
  rw [lmWord, sb2_fieldsPart, sb2_restAfter _ _ 8 (by simp)]
  simp [sb2_hdB]

end Query

section Arith
variable (q : CoordinateQuery)

theorem sb2_m0 : mWord (encodeCoordinateQuery q) 0 = zm (q.n + 8) (q.m 0 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 0

theorem sb2_m1 : mWord (encodeCoordinateQuery q) 1 = zm (q.n + 8) (q.m 1 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 1

theorem sb2_m2 : mWord (encodeCoordinateQuery q) 2 = zm (q.n + 8) (q.m 2 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 2

theorem sb2_m3 : mWord (encodeCoordinateQuery q) 3 = zm (q.n + 8) (q.m 3 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 3

theorem sb2_m4 : mWord (encodeCoordinateQuery q) 4 = zm (q.n + 8) (q.m 4 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 4

theorem sb2_m5 : mWord (encodeCoordinateQuery q) 5 = zm (q.n + 8) (q.m 5 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 5

theorem sb2_m6 : mWord (encodeCoordinateQuery q) 6 = zm (q.n + 8) (q.m 6 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 6

theorem sb2_m7 : mWord (encodeCoordinateQuery q) 7 = zm (q.n + 8) (q.m 7 : ZMod (2^(q.n+8))) :=
  sb2_mWord q 7

theorem sb2_constT (c : ℤ) :
    constW c (templ (encodeCoordinateQuery q)) = zm (q.n + 8) (c : ZMod (2^(q.n+8))) :=
  sb2_constW c (sb2_templ_len q)

theorem sb2_alphaW : alphaW (encodeCoordinateQuery q) = zm (q.n + 8) (PadicInt.toZModPow (q.n+8) alpha) := by
  unfold alphaW
  have h := sb2_templ_len q
  generalize templ (encodeCoordinateQuery q) = T at h ⊢
  rw [hensel_alpha]
  generalize T.length = K at h ⊢
  subst h; rfl

theorem sb2_zetaW : zetaW (encodeCoordinateQuery q) = zm (q.n + 8) (zz q.n) := by
  unfold zetaW
  have h := sb2_templ_len q
  generalize templ (encodeCoordinateQuery q) = T at h ⊢
  rw [hensel_zeta]
  generalize T.length = K at h ⊢
  subst h; rfl

theorem sb2_sqrtW : sqrtW (encodeCoordinateQuery q) = zm (q.n + 8) (zr q.n) := by
  unfold sqrtW
  rw [sb2_alphaW, shl_zm, sb2_constT, addZ_zm]
  congr 1
  simp [zr]

theorem sb2_reW : reW (encodeCoordinateQuery q) = zm (q.n + 8) (sRe q.n q.m) := by
  unfold reW
  simp only [lin, sb2_constT, sb2_m0, sb2_m1, sb2_m2, sb2_m3, sb2_m4, sb2_m5, sb2_m6, sb2_m7, mulW_zm, addZ_zm, sb2_sqrtW]
  congr 1
  unfold sRe; push_cast; ring

theorem sb2_imIW : imIW (encodeCoordinateQuery q) = zm (q.n + 8) (sI q.n q.m) := by
  unfold imIW
  simp only [lin, sb2_constT, sb2_m0, sb2_m1, sb2_m2, sb2_m3, sb2_m4, sb2_m5, sb2_m6, sb2_m7, mulW_zm, addZ_zm, sb2_sqrtW]
  congr 1
  unfold sI; push_cast; ring

theorem sb2_imJW : imJW (encodeCoordinateQuery q) = zm (q.n + 8) (sJ q.n q.m) := by
  unfold imJW
  simp only [lin, sb2_constT, sb2_m0, sb2_m1, sb2_m2, sb2_m3, sb2_m4, sb2_m5, sb2_m6, sb2_m7, mulW_zm, addZ_zm, sb2_sqrtW]
  congr 1
  unfold sJ; push_cast; ring

theorem sb2_imKW : imKW (encodeCoordinateQuery q) = zm (q.n + 8) (sK q.n q.m) := by
  unfold imKW
  simp only [lin, sb2_constT, sb2_m0, sb2_m1, sb2_m2, sb2_m3, sb2_m4, sb2_m5, sb2_m6, sb2_m7, mulW_zm, addZ_zm, sb2_sqrtW]
  congr 1
  unfold sK; push_cast; ring

theorem sb2_g00W : g00W (encodeCoordinateQuery q) = zm (q.n + 8) (sG00 q.n q.m) := by
  unfold g00W
  simp only [sb2_reW, sb2_imIW, sb2_imJW, sb2_imKW, sb2_zetaW, sb2_negZ, sb2_constT, shl_zm,
    mulW_zm, addZ_zm, subZ_zm]
  congr 1
  unfold sG00; push_cast; ring

theorem sb2_g01W : g01W (encodeCoordinateQuery q) = zm (q.n + 8) (sG01 q.n q.m) := by
  unfold g01W
  simp only [sb2_reW, sb2_imIW, sb2_imJW, sb2_imKW, sb2_zetaW, sb2_negZ, sb2_constT, shl_zm,
    mulW_zm, addZ_zm, subZ_zm]
  congr 1
  unfold sG01; push_cast; ring

theorem sb2_g10W : g10W (encodeCoordinateQuery q) = zm (q.n + 8) (sG10 q.n q.m) := by
  unfold g10W
  simp only [sb2_reW, sb2_imIW, sb2_imJW, sb2_imKW, sb2_zetaW, sb2_negZ, sb2_constT, shl_zm,
    mulW_zm, addZ_zm, subZ_zm]
  congr 1
  unfold sG10; push_cast; ring

theorem sb2_g11W : g11W (encodeCoordinateQuery q) = zm (q.n + 8) (sG11 q.n q.m) := by
  unfold g11W
  simp only [sb2_reW, sb2_imIW, sb2_imJW, sb2_imKW, sb2_zetaW, sb2_negZ, sb2_constT, shl_zm,
    mulW_zm, addZ_zm, subZ_zm]
  congr 1
  unfold sG11; push_cast; ring

theorem sb2_numW : numW (encodeCoordinateQuery q) = zm (q.n + 8) (sNum q.n q.t.val q.m) := by
  unfold numW
  rw [sb2_g00W, sb2_g01W, shl_zm, sb2_tWord, mulW_zm, addZ_zm]
  rfl

theorem sb2_denW : denW (encodeCoordinateQuery q) = zm (q.n + 8) (sDen q.n q.t.val q.m) := by
  unfold denW
  rw [sb2_g10W, sb2_g11W, shl_zm, shl_zm, shl_zm, sb2_tWord, mulW_zm, addZ_zm]
  congr 1
  unfold sDen; ring

end Arith

theorem sb2_cast_div (U V k K : ℕ) (hV : V % 2 = 1) (hk : k ≤ K) :
    (U : ZMod (2^k)) * (V : ZMod (2^k))⁻¹ =
      ((((U : ZMod (2^K)) * (V : ZMod (2^K))⁻¹).val : ℕ) : ZMod (2^k)) := by
  have hd : 2^k ∣ 2^K := pow_dvd_pow 2 hk
  have hcop : ∀ j, Nat.Coprime V (2^j) := fun j =>
    Nat.Coprime.pow_right j (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hV))
  have e1 := map_natCast (ZMod.castHom hd (ZMod (2^k)))
    (((U : ZMod (2^K)) * (V : ZMod (2^K))⁻¹).val)
  rw [ZMod.natCast_zmod_val] at e1
  rw [← e1, map_mul, map_natCast]
  congr 1
  have h2 := ZMod.coe_mul_inv_eq_one V (hcop k)
  have h3 := congrArg (ZMod.castHom hd (ZMod (2^k))) (ZMod.coe_mul_inv_eq_one V (hcop K))
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (ZMod.castHom hd (ZMod (2^k)) ((V : ZMod (2^K))⁻¹)) * h2 -
    (V : ZMod (2^k))⁻¹ * h3

theorem laAlgo_spec (q : CoordinateQuery) (hodd : (sDen q.n q.t.val q.m).val / 8 % 2 = 1) :
    laAlgo (encodeCoordinateQuery q) = specAnswer q.n q.t.val q.m q.liftMode := by
  have hb : (((sDen q.n q.t.val q.m).val / 8 : ℕ) : ZMod (2^(q.n+8))).val % 2 = 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _))]
    exact hodd
  have hres : resW (encodeCoordinateQuery q) = zm (q.n + 8)
      ((((sNum q.n q.t.val q.m).val / 8 : ℕ) : ZMod (2^(q.n+8))) *
        (((sDen q.n q.t.val q.m).val / 8 : ℕ) : ZMod (2^(q.n+8)))⁻¹) := by
    unfold resW
    rw [sb2_numW, sb2_denW, sb2_shr3, sb2_shr3, divW_zm _ _ _ hb]
  have hA : specA q.n q.t.val q.m = _ :=
    sb2_cast_div ((sNum q.n q.t.val q.m).val / 8) ((sDen q.n q.t.val q.m).val / 8) (q.n + 1)
      (q.n + 8) hodd (by omega)
  unfold laAlgo specAnswer
  rw [sb2_lmWord, sb2_tw_enc, hres, hA, ZMod.val_natCast]
  unfold zm
  cases q.liftMode
  · simp only [List.headD_cons, Bool.false_eq_true, if_false]
    rw [sb2_takeZ, List.length_replicate, sb2_take_bits _ _ _ (by omega), sb2_bits_mod]
  · simp only [List.headD_cons, if_true]
    rw [sb2_bitAtZ, List.length_replicate, sb2_bitAt_bits _ _ _ (by omega),
      sb2_bit_mod _ _ _ (by omega)]

end RamanujanLiftTower136.Tower.LA


namespace RamanujanLiftTower136.Tower.LA
open RamanujanLiftTower136.Tower

local notation "φ" K => PadicInt.toZModPow (p := 2) K
set_option linter.unusedSimpArgs false

lemma sc_twelve (y : ℤ_[2]) : 12 * (y * u3) = 4 * y := by
  linear_combination 4 * y * u3_mul

lemma sc_zr (n : ℕ) : zr n = 4 * (φ (n+8)) aH + 3 := by
  unfold zr; rw [alpha_eq, map_mul, map_ofNat]; ring

lemma sc_zz (n : ℕ) : zz n = 2 * (φ (n+8)) cH := by
  unfold zz; rw [zeta_eq, map_mul, map_ofNat]

lemma sc_G00 (n : ℕ) (m : Fin 8 → ℤ) : sG00 n m = (φ (n+8)) (12 * G00 m) := by
  unfold G00; rw [sc_twelve]
  simp only [sG00, sRe, sI, sJ, sK, sc_zr, sc_zz, map_add, map_mul, map_sub, map_neg, map_intCast,
    map_ofNat]
  push_cast; ring

lemma sc_G01 (n : ℕ) (m : Fin 8 → ℤ) : sG01 n m = (φ (n+8)) (12 * (2 * G01h m)) := by
  rw [show (12 : ℤ_[2]) * (2 * G01h m) = 2 * (12 * G01h m) by ring]
  unfold G01h; rw [sc_twelve]
  simp only [sG01, sRe, sI, sJ, sK, sc_zr, sc_zz, map_add, map_mul, map_sub, map_neg, map_intCast,
    map_ofNat]
  push_cast; ring

lemma sc_G10 (n : ℕ) (m : Fin 8 → ℤ) : sG10 n m = (φ (n+8)) (12 * G10 m) := by
  unfold G10; rw [sc_twelve]
  simp only [sG10, sRe, sI, sJ, sK, sc_zr, sc_zz, map_add, map_mul, map_sub, map_neg, map_intCast,
    map_ofNat]
  push_cast; ring

lemma sc_G11 (n : ℕ) (m : Fin 8 → ℤ) : sG11 n m = (φ (n+8)) (12 * G11 m) := by
  unfold G11; rw [sc_twelve]
  simp only [sG11, sRe, sI, sJ, sK, sc_zr, sc_zz, map_add, map_mul, map_sub, map_neg, map_intCast,
    map_ofNat]
  push_cast; ring

lemma sc_num (n t : ℕ) (m : Fin 8 → ℤ) :
    sNum n t m = (φ (n+8)) (8 * (3 * (G00 m * (t : ℤ_[2]) + G01h m))) := by
  rw [sNum, sc_G00, sc_G01]; simp only [map_add, map_mul, map_ofNat, map_natCast]; ring

lemma sc_den (n t : ℕ) (m : Fin 8 → ℤ) :
    sDen n t m = (φ (n+8)) (8 * (3 * (2 * G10 m * (t : ℤ_[2]) + G11 m))) := by
  rw [sDen, sc_G10, sc_G11]; simp only [map_add, map_mul, map_ofNat, map_natCast]; ring

lemma sc_div8 (n : ℕ) (y : ℤ_[2]) :
    ((φ (n+8)) (8 * y)).val / 8 = ((φ (n+8)) y).val % 2^(n+5) := by
  have h8 : 8 < 2^(n+8) := by
    have := Nat.one_le_two_pow (n := n); rw [pow_add]; omega
  rw [map_mul, ZMod.val_mul, map_ofNat, show (8 : ZMod (2^(n+8))) = ((8 : ℕ) : ZMod (2^(n+8))) by
    norm_cast, ZMod.val_natCast, Nat.mod_eq_of_lt h8]
  generalize ((φ (n+8)) y).val = v
  rw [show 2^(n+8) = 8 * 2^(n+5) by rw [pow_add, pow_add]; ring, Nat.mul_mod_mul_left]
  omega

lemma sc_cast (n : ℕ) (y : ℤ_[2]) :
    ((((φ (n+8)) y).val % 2^(n+5) : ℕ) : ZMod (2^(n+1))) = (φ (n+1)) y := by
  rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), ZMod.natCast_mod,
    ZMod.natCast_val, PadicInt.cast_toZModPow _ _ (by omega)]

lemma sc_odd (K : ℕ) (hK : K ≠ 0) {y : ℤ_[2]} (hy : IsUnit y) : ((φ K) y).val % 2 = 1 := by
  obtain ⟨u, hu⟩ := hy.map (φ K)
  have h := ZMod.val_coe_unit_coprime u
  rw [hu] at h
  have h2 : Nat.Coprime ((φ K) y).val 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 hK) h
  rw [Nat.coprime_two_right] at h2
  exact Nat.odd_iff.1 h2

lemma sc_nrd (q : CoordinateQuery) : nrd (fromCoordinates q.m) = primeGenerator q.p := by
  have h := q.selected
  unfold labels at h
  simp only [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter] at h
  exact h.2.1

lemma sc_ed_gen (p : ℕ) : embedDyadic (primeGenerator p) =
    ((((balancedCoordinates p (smallerRoot p)).1 : ℤ_[2]) +
      2 * ((balancedCoordinates p (smallerRoot p)).2 : ℤ_[2]) +
      2 * ((balancedCoordinates p (smallerRoot p)).2 : ℤ_[2]) * aH : ℤ_[2]) : ℚ_[2]) := by
  simp [embedDyadic, primeGenerator, omega_eq, coe_alpha, coe_two_Zp]
  ring

lemma sc_a_odd (p : ℕ) (hp : admissible p) : ¬ (2 : ℤ) ∣ (balancedCoordinates p (smallerRoot p)).1 := by
  have hT := (balancedCoordinates_spec p hp).1
  rintro ⟨k, hk⟩
  rw [hk] at hT
  have hpo : p % 2 = 1 := by
    rcases hp.1.eq_two_or_odd with h | h
    · have := hp.2; omega
    · exact h
  have : (p : ℤ) = 2 * (2*k^2 + k * (balancedCoordinates p (smallerRoot p)).2
    - 2 * (balancedCoordinates p (smallerRoot p)).2 ^ 2) := by rw [← hT]; ring
  omega

lemma sc_good (q : CoordinateQuery) :
    GoodMat (psi (conjugate (fromCoordinates q.m))) (G00 q.m) (G01h q.m) (G10 q.m) (G11 q.m) := by
  obtain ⟨h00, h01, h10, h11⟩ := psi_conj_fc q.m
  refine ⟨h00, h01, h10, h11, ?_⟩
  have hdet := det_psi (conjugate (fromCoordinates q.m))
  rw [nrd_conj, sc_nrd, sc_ed_gen, Matrix.det_fin_two, h00, h01, h10, h11] at hdet
  set a := (balancedCoordinates q.p (smallerRoot q.p)).1
  set b := (balancedCoordinates q.p (smallerRoot q.p)).2
  push_cast [coe_two_Zp] at hdet
  have he : G00 q.m * G11 q.m - 2 * G01h q.m * G10 q.m = (a : ℤ_[2]) + 2 * b + 2 * b * aH := by
    apply PadicInt.ext
    push_cast [coe_two_Zp]
    linear_combination hdet
  rw [he]
  apply isUnit_of_sub_two_mul (y := (b : ℤ_[2]) + b * aH)
  rw [show (a : ℤ_[2]) + 2 * b + 2 * b * aH - 2 * (b + b * aH) = a by ring,
    PadicInt.isUnit_iff]
  exact norm_odd_Zp a (sc_a_odd q.p q.primeCondition)

lemma sc_Dunit (q : CoordinateQuery) :
    IsUnit (3 * (2 * G10 q.m * ((q.t.val : ℕ) : ℤ_[2]) + G11 q.m)) :=
  three_unit.mul (den_unit (sc_good q).unitE _)

theorem sDen_odd (q : CoordinateQuery) : (sDen q.n q.t.val q.m).val / 8 % 2 = 1 := by
  rw [sc_den, sc_div8, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
  exact sc_odd _ (by omega) (sc_Dunit q)

lemma sc_specA (q : CoordinateQuery) :
    specA q.n q.t.val q.m = (φ (q.n+1))
      (phi (psi (conjugate (fromCoordinates q.m))) ((q.t.val : ℕ) : ℤ_[2])) := by
  have hs := phi_spec (sc_good q) ((q.t.val : ℕ) : ℤ_[2])
  have hN : 3 * (G00 q.m * ((q.t.val : ℕ) : ℤ_[2]) + G01h q.m) =
      phi (psi (conjugate (fromCoordinates q.m))) ((q.t.val : ℕ) : ℤ_[2]) *
        (3 * (2 * G10 q.m * ((q.t.val : ℕ) : ℤ_[2]) + G11 q.m)) := by
    linear_combination (-3) * hs
  unfold specA
  rw [sc_num, sc_den, sc_div8, sc_div8, sc_cast, sc_cast, hN, map_mul, mul_assoc,
    ZMod.mul_inv_of_unit _ ((sc_Dunit q).map _), mul_one]

lemma sc_bits (n x : ℕ) : bits n x = bits n (x % 2^n) := by
  unfold bits
  congr 1; funext i
  have hi := i.2
  congr 1
  rw [show 2^n = 2^i.val * 2^(n - i.val) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem specAnswer_eq (q : CoordinateQuery) :
    specAnswer q.n q.t.val q.m q.liftMode = coordinateAnswer q := by
  unfold specAnswer coordinateAnswer
  rw [sc_specA]
  cases q.liftMode
  · simp only [Bool.false_eq_true, if_false]
    rw [sc_bits, ← PadicInt.cast_toZModPow q.n (q.n+1) (by omega), ← ZMod.natCast_val,
      ZMod.val_natCast]
  · rfl

end RamanujanLiftTower136.Tower.LA



namespace RamanujanLiftTower136.Tower.LA
open Turing.MultiTapeTM

theorem da_tr_len {Q : Type} (τ : Transducer Bool Q) (h1 : ∀ q a, (τ.step q a).2.length = 1)
    (h2 : ∀ q, (τ.final q).length = 0) (w : List Bool) (q : Q) :
    (τ.run q w).length = w.length := by
  induction w generalizing q with
  | nil => simp only [Transducer.run_nil, h2, List.length_nil]
  | cons a w ih =>
    simp only [Transducer.run_cons, List.length_append, h1, ih, List.length_cons]; omega

theorem da_zip_len {Q : Type} (τ : ZipTransducer Q)
    (h1 : ∀ q a ob, (τ.step q (some a, ob)).2.length = 1)
    (h2 : ∀ q b, (τ.step q (none, some b)).2.length = 0)
    (h3 : ∀ q, (τ.final q).length = 0) (u v : List Bool) (q : Q) :
    (τ.run q u v).length = u.length := by
  induction u generalizing v q with
  | nil =>
    induction v generalizing q with
    | nil => simp only [ZipTransducer.run_nil_nil, h3, List.length_nil]
    | cons b v ih => simp only [ZipTransducer.run_nil_cons, List.length_append, h2, ih]; rfl
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [ZipTransducer.run_cons_nil, List.length_append, h1, ih, List.length_cons]; omega
    | cons b v =>
      simp only [ZipTransducer.run_cons_cons, List.length_append, h1, ih, List.length_cons]; omega

theorem da_addZ_len (u v : List Bool) : (addZ u v).length = u.length :=
  da_zip_len zAdd (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) u v _

theorem da_subZ_len (u v : List Bool) : (subZ u v).length = u.length :=
  da_zip_len zSub (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) u v _

theorem da_shl_len (w : List Bool) : (shl w).length = w.length :=
  da_tr_len trSHL (fun _ _ => rfl) (fun _ => rfl) w _

theorem da_shr_true (w : List Bool) : (trSHR.run true w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show ([a] ++ trSHR.run true w).length = _
    simp only [List.length_append, ih, List.length_cons, List.length_nil]; omega

theorem da_shr_len (w : List Bool) : (shr w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a w =>
    show ([] ++ trSHR.run true w).length = _
    rw [List.nil_append, da_shr_true, List.length_cons]

theorem da_tr {Q : Type} [Finite Q] (τ : Transducer Bool Q) :
    ComputableTidilyInDegree (fun w => τ.run τ.q₀ w) encBits encBits 1 1 :=
  ComputableTidilyInDegree.of_bounds ((DegreeBounded.self.smul 4).add_const 8)
    (DegreeBounded.const 0) (τ.computableTidilyInTimeAndSpace fun _ => rfl)

theorem da_zip {Q : Type} [Finite Q] (τ : ZipTransducer Q) :
    ComputableTidilyInDegree (fun p : List Bool × List Bool => τ.run τ.q₀ p.1 p.2)
      (encPair encBits encBits) encBits 1 1 := by
  have h : ComputableInDegree (fun p : List Bool × List Bool => τ.run τ.q₀ p.1 p.2)
      (encPair encBits encBits) encBits 1 1 := τ.computableInDegree fun _ => rfl
  obtain ⟨t, s, ht, hs, k, Q', hfin, tm, htm⟩ := Internal.NormalForm.degree h
  exact ⟨⟨t, s, ht, hs, k, Q', hfin, tm, htm⟩, h.2⟩

theorem da_c_tw : ComputableTidilyInDegree tw encBits encBits 1 1 := da_tr trTW
theorem da_c_dz : ComputableTidilyInDegree dz encBits encBits 1 1 := da_tr trDZ
theorem da_c_tl : ComputableTidilyInDegree tl encBits encBits 1 1 := da_tr trTL
theorem da_c_hdB : ComputableTidilyInDegree hdB encBits encBits 1 1 := da_tr trHD
theorem da_c_app2 : ComputableTidilyInDegree app2 encBits encBits 1 1 := da_tr trAPP
theorem da_c_shl : ComputableTidilyInDegree shl encBits encBits 1 1 := da_tr trSHL
theorem da_c_shr : ComputableTidilyInDegree shr encBits encBits 1 1 := da_tr trSHR
theorem da_c_const (c : ℤ) : ComputableTidilyInDegree (constW c) encBits encBits 1 1 :=
  da_tr (trConst c)

abbrev da_P := encPair encBits encBits

theorem da_c_addZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => addZ p.1 p.2)
    da_P encBits 1 1 := da_zip zAdd
theorem da_c_subZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => subZ p.1 p.2)
    da_P encBits 1 1 := da_zip zSub
theorem da_c_takeZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => takeZ p.1 p.2)
    da_P encBits 1 1 := da_zip zTake
theorem da_c_fitZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => fitZ p.1 p.2)
    da_P encBits 1 1 := da_zip zFit
theorem da_c_dropZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => dropZ p.1 p.2)
    da_P encBits 1 1 := da_zip zDrop
theorem da_c_bitAtZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => bitAtZ p.1 p.2)
    da_P encBits 1 1 := da_zip zBitAt
theorem da_c_maskZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => maskZ p.1 p.2)
    da_P encBits 1 1 := da_zip zMask
theorem da_c_sgnZ : ComputableTidilyInDegree (fun p : List Bool × List Bool => sgnZ p.1 p.2)
    da_P encBits 1 1 := da_zip zSgn

section Closure
variable {α : Type} {encIn : α ↪ List Bool} {d : ℕ}

theorem da_un {op : List Bool → List Bool} {dop : ℕ}
    (hop : ComputableTidilyInDegree op encBits encBits dop 1) {φ : α → List Bool}
    (h : ComputableTidilyInDegree φ encIn encBits d 1) (hd : dop ≤ d := by omega) :
    ComputableTidilyInDegree (fun x => op (φ x)) encIn encBits d 1 :=
  (hop.comp h).mono (max_le le_rfl (by rw [one_mul]; exact hd)) (by decide)

theorem da_bin {op : List Bool → List Bool → List Bool} {dop : ℕ}
    (hop : ComputableTidilyInDegree (fun p : List Bool × List Bool => op p.1 p.2)
      da_P encBits dop 1) {φ ψ : α → List Bool}
    (h₁ : ComputableTidilyInDegree φ encIn encBits d 1)
    (h₂ : ComputableTidilyInDegree ψ encIn encBits d 1) (hd : dop ≤ d := by omega) :
    ComputableTidilyInDegree (fun x => op (φ x) (ψ x)) encIn encBits d 1 :=
  (hop.comp (h₁.prod h₂)).mono (max_le (max_self d).le (by rw [max_self, one_mul]; exact hd))
    (by decide)

abbrev da_encSt : St ↪ List Bool := encPair encBits (encPair encBits (encPair encBits encBits))

theorem da_tup {g₁ g₂ g₃ g₄ : α → List Bool}
    (h₁ : ComputableTidilyInDegree g₁ encIn encBits d 1)
    (h₂ : ComputableTidilyInDegree g₂ encIn encBits d 1)
    (h₃ : ComputableTidilyInDegree g₃ encIn encBits d 1)
    (h₄ : ComputableTidilyInDegree g₄ encIn encBits d 1) :
    ComputableTidilyInDegree (fun x => ((g₁ x, g₂ x, g₃ x, g₄ x) : St)) encIn da_encSt d 1 :=
  (h₁.prod (h₂.prod (h₃.prod h₄))).mono (by simp) (by simp)

end Closure

theorem da_p1 : ComputableTidilyInDegree (fun s : St => s.1) da_encSt encBits 1 1 :=
  ComputableTidilyInDegree.fst _ _
theorem da_p2 : ComputableTidilyInDegree (fun s : St => s.2.1) da_encSt encBits 1 1 :=
  ((ComputableTidilyInDegree.fst encBits (encPair encBits encBits)).comp
    (ComputableTidilyInDegree.snd encBits (encPair encBits (encPair encBits encBits)))).mono
theorem da_p3 : ComputableTidilyInDegree (fun s : St => s.2.2.1) da_encSt encBits 1 1 :=
  ((ComputableTidilyInDegree.fst encBits encBits).comp
    ((ComputableTidilyInDegree.snd encBits (encPair encBits encBits)).comp
    (ComputableTidilyInDegree.snd encBits (encPair encBits (encPair encBits encBits))))).mono
theorem da_p4 : ComputableTidilyInDegree (fun s : St => s.2.2.2) da_encSt encBits 1 1 :=
  ((ComputableTidilyInDegree.snd encBits encBits).comp
    ((ComputableTidilyInDegree.snd encBits (encPair encBits encBits)).comp
    (ComputableTidilyInDegree.snd encBits (encPair encBits (encPair encBits encBits))))).mono

def da_len (s : St) : ℕ × ℕ × ℕ × ℕ :=
  (s.1.length, s.2.1.length, s.2.2.1.length, s.2.2.2.length)

theorem da_encSt_len (s : St) : (da_encSt s).length =
    2 * s.1.length + 1 + (2 * s.2.1.length + 1 + (2 * s.2.2.1.length + 1 + s.2.2.2.length)) := by
  simp only [length_encPair, encBits_apply]

theorem da_fold_len (step : St → St) (h : ∀ s, da_len (step s) = da_len s) (l : List Bool)
    (s : St) : da_len (l.foldl (fun s _ => step s) s) = da_len s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, h]

theorem da_fold {α : Type} {encIn : α ↪ List Bool} {list : α → List Bool} {init : α → St}
    {step : St → St}
    (hl : ComputableTidilyInDegree list encIn encBits 1 1)
    (hi : ComputableTidilyInDegree init encIn da_encSt 1 1)
    (hs : ComputableTidilyInDegree step da_encSt da_encSt 1 1)
    (hlen : ∀ s, da_len (step s) = da_len s) :
    ComputableTidilyInDegree (fun x => (list x).foldl (fun s _ => step s) (init x))
      encIn da_encSt 2 1 := by
  have hstep : ComputableTidilyInDegree (fun p : St × Bool => (fun (s : St) (_ : Bool) => step s)
      p.1 p.2) (encPair da_encSt encBool) da_encSt 1 1 :=
    (hs.comp (ComputableTidilyInDegree.fst da_encSt encBool)).mono
  have hstates : ∀ x, ∀ i ≤ (list x).length,
      (da_encSt (((list x).take i).foldl (fun s _ => step s) (init x))).length ≤
        (da_encSt (init x)).length := by
    intro x i _
    have e := da_fold_len step hlen ((list x).take i) (init x)
    simp only [da_len, Prod.mk.injEq] at e
    rw [da_encSt_len, da_encSt_len, e.1, e.2.1, e.2.2.1, e.2.2.2]
  have := ComputableTidilyInDegree.foldl' (encA := encBool) (encL := encBits) (list := list)
    (init := init) (step := fun s _ => step s) hl hi hstep hi.2 hstates
  exact this.mono

theorem da_henselStep (c : ℤ) :
    ComputableTidilyInDegree (henselStep c) da_encSt da_encSt 1 1 :=
  da_tup (da_bin da_c_addZ da_p1 (da_bin da_c_maskZ da_p2 da_p3))
    (da_un da_c_shr (da_bin da_c_addZ da_p2 (da_bin da_c_maskZ da_p2
      (da_bin da_c_addZ (da_bin da_c_addZ (da_un da_c_shl da_p1) (da_un (da_c_const c) da_p1))
        da_p3))))
    (da_un da_c_shl da_p3) da_p4

theorem da_henselStep_len (c : ℤ) (s : St) : da_len (henselStep c s) = da_len s := by
  simp only [da_len, henselStep, da_addZ_len, da_shr_len, da_shl_len]

theorem da_divStep : ComputableTidilyInDegree divStep da_encSt da_encSt 1 1 :=
  da_tup (da_un da_c_shr (da_bin da_c_subZ da_p1 (da_bin da_c_maskZ da_p1 da_p4)))
    (da_bin da_c_addZ da_p2 (da_bin da_c_maskZ da_p1 da_p3)) (da_un da_c_shl da_p3) da_p4

theorem da_divStep_len (s : St) : da_len (divStep s) = da_len s := by
  simp only [da_len, divStep, da_addZ_len, da_subZ_len, da_shr_len, da_shl_len]

theorem da_mulStep : ComputableTidilyInDegree mulStep da_encSt da_encSt 1 1 :=
  da_tup (da_bin da_c_addZ da_p1 (da_bin da_c_maskZ da_p3 da_p2)) (da_un da_c_shl da_p2)
    (da_un da_c_shr da_p3) da_p4

theorem da_mulStep_len (s : St) : da_len (mulStep s) = da_len s := by
  simp only [da_len, mulStep, da_addZ_len, da_shr_len, da_shl_len]

theorem da_id : ComputableTidilyInDegree (fun w : List Bool => w) encBits encBits 1 1 :=
  ComputableTidilyInDegree.of_eq fun _ => rfl

theorem da_hensel (c c₀ : ℤ) : ComputableTidilyInDegree (hensel c c₀) encBits encBits 2 1 := by
  have hi : ComputableTidilyInDegree (fun T : List Bool => ((constW 0 T, constW c₀ T, constW 1 T, T) : St))
      encBits da_encSt 1 1 :=
    da_tup (da_un (da_c_const 0) da_id) (da_un (da_c_const c₀) da_id) (da_un (da_c_const 1) da_id)
      da_id
  have hf := da_fold da_id hi (da_henselStep c) (da_henselStep_len c)
  exact (ComputableTidilyInDegree.fst' hf).mono

theorem da_q1 : ComputableTidilyInDegree (fun p : List Bool × List Bool => p.1) da_P encBits 1 1 :=
  ComputableTidilyInDegree.fst _ _
theorem da_q2 : ComputableTidilyInDegree (fun p : List Bool × List Bool => p.2) da_P encBits 1 1 :=
  ComputableTidilyInDegree.snd _ _

theorem da_mulW : ComputableTidilyInDegree (fun p : List Bool × List Bool => mulW p.1 p.2)
    da_P encBits 2 1 := by
  have hi : ComputableTidilyInDegree
      (fun p : List Bool × List Bool => ((constW 0 p.1, p.1, fitZ p.1 p.2, p.1) : St))
      da_P da_encSt 1 1 :=
    da_tup (da_un (da_c_const 0) da_q1) da_q1 (da_bin da_c_fitZ da_q1 da_q2) da_q1
  have hf := da_fold da_q1 hi da_mulStep da_mulStep_len
  exact (ComputableTidilyInDegree.fst' hf).mono

theorem da_divW : ComputableTidilyInDegree (fun p : List Bool × List Bool => divW p.1 p.2)
    da_P encBits 2 1 := by
  have hi : ComputableTidilyInDegree
      (fun p : List Bool × List Bool => ((p.1, constW 0 p.1, constW 1 p.1, p.2) : St))
      da_P da_encSt 1 1 :=
    da_tup da_q1 (da_un (da_c_const 0) da_q1) (da_un (da_c_const 1) da_q1) da_q2
  have hf := da_fold da_q1 hi da_divStep da_divStep_len
  exact (ComputableTidilyInDegree.fst' (ComputableTidilyInDegree.snd' hf)).mono

abbrev DaG (φ : List Bool → List Bool) : Prop := ComputableTidilyInDegree φ encBits encBits 3 1

theorem da_g_id : DaG (fun w => w) := da_id.mono

theorem da_restAfter (k : ℕ) : DaG (restAfter k) := by
  induction k with
  | zero => exact (ComputableTidilyInDegree.of_eq fun _ => rfl).mono
  | succ k ih =>
    have e : restAfter (k + 1) =
        fun R => dropZ (tw (tl (restAfter k R))) (dz (tl (restAfter k R))) := by
      funext R; rfl
    rw [e]
    have h1 : DaG (fun R => tl (restAfter k R)) := da_un da_c_tl ih
    exact da_bin da_c_dropZ (da_un da_c_tw h1) (da_un da_c_dz h1)

theorem da_fieldW {T R : List Bool → List Bool} (hT : DaG T) (hR : DaG R) (k : ℕ) :
    DaG (fun x => fieldW (T x) (R x) k) := by
  have hr : DaG (fun x => restAfter k (R x)) := da_un (da_restAfter k) hR
  have h1 : DaG (fun x => tl (restAfter k (R x))) := da_un da_c_tl hr
  have h2 : DaG (fun x => takeZ (tw (tl (restAfter k (R x)))) (dz (tl (restAfter k (R x))))) :=
    da_bin da_c_takeZ (da_un da_c_tw h1) (da_un da_c_dz h1)
  have h3 : DaG (fun x => fitZ (T x) (takeZ (tw (tl (restAfter k (R x))))
      (dz (tl (restAfter k (R x)))))) := da_bin da_c_fitZ hT h2
  have h4 : DaG (fun x => sgnZ (hdB (restAfter k (R x))) (fitZ (T x)
      (takeZ (tw (tl (restAfter k (R x)))) (dz (tl (restAfter k (R x))))))) :=
    da_bin da_c_sgnZ (da_un da_c_hdB hr) h3
  exact h4

theorem da_tw : DaG tw := da_un da_c_tw da_g_id
theorem da_dz : DaG dz := da_un da_c_dz da_g_id

theorem da_templ : DaG templ := by
  have h1 : DaG (fun w => app2 (tw w)) := da_un da_c_app2 da_tw
  have h2 : DaG (fun w => app2 (app2 (tw w))) := da_un da_c_app2 h1
  have h3 : DaG (fun w => app2 (app2 (app2 (tw w)))) := da_un da_c_app2 h2
  exact da_un da_c_app2 h3

theorem da_fieldsPart : DaG fieldsPart := da_bin da_c_dropZ da_tw da_dz

theorem da_tWord : DaG tWord := da_bin da_c_fitZ da_templ (da_bin da_c_takeZ da_tw da_dz)

theorem da_mWord (s : ℕ) : DaG (fun w => mWord w s) := da_fieldW da_templ da_fieldsPart s

theorem da_lmWord : DaG lmWord := da_un da_c_hdB (da_un (da_restAfter 8) da_fieldsPart)

theorem da_negZ {φ : List Bool → List Bool} (h : DaG φ) : DaG (fun w => negZ (φ w)) :=
  da_bin da_c_subZ (da_un (da_c_const 0) h) h

theorem da_constT (c : ℤ) : DaG (fun w => constW c (templ w)) := da_un (da_c_const c) da_templ

theorem da_lin_nil {T : List Bool → List Bool} (hT : DaG T) : DaG (fun x => lin (T x) []) := by
  show DaG (fun x => constW 0 (T x))
  exact da_un (da_c_const 0) hT

theorem da_lin_cons {T w : List Bool → List Bool} {l : List Bool → List (ℤ × List Bool)}
    (c : ℤ) (hT : DaG T) (hw : DaG w) (hl : DaG (fun x => lin (T x) (l x))) :
    DaG (fun x => lin (T x) ((c, w x) :: l x)) := by
  show DaG (fun x => addZ (mulW (constW c (T x)) (w x)) (lin (T x) (l x)))
  exact da_bin da_c_addZ (da_bin da_mulW (da_un (da_c_const c) hT) hw) hl

theorem da_alphaW : DaG alphaW := da_un (da_hensel 3 (-2)) da_templ
theorem da_zetaW : DaG zetaW := da_un (da_hensel 1 2) da_templ
theorem da_sqrtW : DaG sqrtW := da_bin da_c_addZ (da_un da_c_shl da_alphaW) (da_constT 3)

theorem da_reW : DaG reW := by
  have hl1 : DaG (fun w => lin (templ w) [(12, mWord w 0), (6, mWord w 1), (15, mWord w 4),
      (33, mWord w 5), (-51, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 0) <| da_lin_cons _ da_templ (da_mWord 1) <|
    da_lin_cons _ da_templ (da_mWord 4) <| da_lin_cons _ da_templ (da_mWord 5) <|
    da_lin_cons _ da_templ (da_mWord 7) <| da_lin_nil da_templ
  have hl2 : DaG (fun w => lin (templ w) [(6, mWord w 1), (3, mWord w 4), (9, mWord w 5),
      (-6, mWord w 6), (-3, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 1) <| da_lin_cons _ da_templ (da_mWord 4) <|
    da_lin_cons _ da_templ (da_mWord 5) <| da_lin_cons _ da_templ (da_mWord 6) <|
    da_lin_cons _ da_templ (da_mWord 7) <| da_lin_nil da_templ
  exact da_bin da_c_addZ hl1 (da_bin da_mulW hl2 da_sqrtW)

theorem da_imIW : DaG imIW := by
  have hl1 : DaG (fun w => lin (templ w) [(30, mWord w 2), (66, mWord w 3), (6, mWord w 6),
      (3, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 2) <| da_lin_cons _ da_templ (da_mWord 3) <|
    da_lin_cons _ da_templ (da_mWord 6) <| da_lin_cons _ da_templ (da_mWord 7) <|
    da_lin_nil da_templ
  have hl2 : DaG (fun w => lin (templ w) [(6, mWord w 2), (18, mWord w 3), (3, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 2) <| da_lin_cons _ da_templ (da_mWord 3) <|
    da_lin_cons _ da_templ (da_mWord 7) <| da_lin_nil da_templ
  exact da_bin da_c_addZ hl1 (da_bin da_mulW hl2 da_sqrtW)

theorem da_imJW : DaG imJW := by
  have hl1 : DaG (fun w => lin (templ w) [(15, mWord w 4), (33, mWord w 5), (17, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 4) <| da_lin_cons _ da_templ (da_mWord 5) <|
    da_lin_cons _ da_templ (da_mWord 7) <| da_lin_nil da_templ
  have hl2 : DaG (fun w => lin (templ w) [(3, mWord w 4), (9, mWord w 5), (2, mWord w 6),
      (1, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 4) <| da_lin_cons _ da_templ (da_mWord 5) <|
    da_lin_cons _ da_templ (da_mWord 6) <| da_lin_cons _ da_templ (da_mWord 7) <|
    da_lin_nil da_templ
  exact da_bin da_c_addZ hl1 (da_bin da_mulW hl2 da_sqrtW)

theorem da_imKW : DaG imKW := by
  have hl1 : DaG (fun w => lin (templ w) [(2, mWord w 6), (1, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 6) <| da_lin_cons _ da_templ (da_mWord 7) <|
    da_lin_nil da_templ
  have hl2 : DaG (fun w => lin (templ w) [(1, mWord w 7)]) :=
    da_lin_cons _ da_templ (da_mWord 7) <| da_lin_nil da_templ
  exact da_bin da_c_addZ hl1 (da_bin da_mulW hl2 da_sqrtW)

theorem da_g00W : DaG g00W := by
  have h1 : DaG (fun w => subZ (subZ (reW w) (imIW w)) (negZ (imJW w))) :=
    da_bin da_c_subZ (da_bin da_c_subZ da_reW da_imIW) (da_negZ da_imJW)
  have h2 : DaG (fun w => addZ (constW 1 (templ w)) (shl (zetaW w))) :=
    da_bin da_c_addZ (da_constT 1) (da_un da_c_shl da_zetaW)
  exact da_bin da_c_addZ h1 (da_bin da_mulW (da_negZ da_imKW) h2)

theorem da_g01W : DaG g01W := by
  have h1 : DaG (fun w => mulW (negZ (imIW w)) (addZ (constW 1 (templ w)) (zetaW w))) :=
    da_bin da_mulW (da_negZ da_imIW) (da_bin da_c_addZ (da_constT 1) da_zetaW)
  have h2 : DaG (fun w => mulW (negZ (imKW w)) (subZ (zetaW w) (constW 1 (templ w)))) :=
    da_bin da_mulW (da_negZ da_imKW) (da_bin da_c_subZ da_zetaW (da_constT 1))
  exact da_bin da_c_addZ (da_bin da_c_addZ h1 (da_un da_c_shl da_imJW)) h2

theorem da_g10W : DaG g10W := by
  have h1 : DaG (fun w => mulW (negZ (imIW w)) (zetaW w)) :=
    da_bin da_mulW (da_negZ da_imIW) da_zetaW
  have h2 : DaG (fun w => mulW (negZ (imKW w)) (addZ (zetaW w) (constW 2 (templ w)))) :=
    da_bin da_mulW (da_negZ da_imKW) (da_bin da_c_addZ da_zetaW (da_constT 2))
  exact da_bin da_c_subZ (da_bin da_c_subZ h1 (da_un da_c_shl da_imJW)) h2

theorem da_g11W : DaG g11W := by
  have h1 : DaG (fun w => addZ (subZ (reW w) (negZ (imIW w))) (negZ (imJW w))) :=
    da_bin da_c_addZ (da_bin da_c_subZ da_reW (da_negZ da_imIW)) (da_negZ da_imJW)
  have h2 : DaG (fun w => mulW (negZ (imKW w)) (addZ (shl (zetaW w)) (constW 1 (templ w)))) :=
    da_bin da_mulW (da_negZ da_imKW) (da_bin da_c_addZ (da_un da_c_shl da_zetaW) (da_constT 1))
  exact da_bin da_c_subZ h1 h2

theorem da_numW : DaG numW :=
  da_bin da_c_addZ (da_bin da_mulW (da_un da_c_shl da_g00W) da_tWord) da_g01W

theorem da_denW : DaG denW :=
  da_bin da_c_addZ (da_bin da_mulW (da_un da_c_shl (da_un da_c_shl da_g10W)) da_tWord)
    (da_un da_c_shl da_g11W)

theorem da_resW : DaG resW := by
  have h1 : DaG (fun w => shr (shr (shr (numW w)))) :=
    da_un da_c_shr (da_un da_c_shr (da_un da_c_shr da_numW))
  have h2 : DaG (fun w => shr (shr (shr (denW w)))) :=
    da_un da_c_shr (da_un da_c_shr (da_un da_c_shr da_denW))
  exact da_bin da_divW h1 h2

theorem laAlgo_degree : ComputableTidilyInDegree laAlgo encBits encBits 3 1 := by
  have hA : DaG (fun w => bitAtZ (tw w) (resW w)) := da_bin da_c_bitAtZ da_tw da_resW
  have hB : DaG (fun w => takeZ (tw w) (resW w)) := da_bin da_c_takeZ da_tw da_resW
  have hc : ComputableTidilyInDegree (fun w => (lmWord w).headD false) encBits encBool 3 1 :=
    ((ComputableTidilyInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp
      da_lmWord).mono
  have h := ComputableTidilyInDegree.ite hc (hA.restrict _) (hB.restrict _)
  exact h.mono

end RamanujanLiftTower136.Tower.LA


set_option linter.all false
set_option maxHeartbeats 4000000

namespace Turing.TM2

def stepTotal {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (cfg : Cfg Γ Λ σ) : Cfg Γ Λ σ :=
  cfg.l.elim cfg (fun l => stepAux (M l) cfg.var cfg.stk)

end Turing.TM2

namespace Turing.MultiTapeTM.ToTM2

@[ext]
structure Input (Symbol : Type) where

  left : List Symbol

  right : List Symbol

  atLeft : Bool
deriving Inhabited

namespace Input

variable {Symbol : Type}

def init (input : List Symbol) : Input Symbol := ⟨[], input, false⟩

def read (z : Input Symbol) : Option Symbol :=
  if z.atLeft then none else z.right.head?

def moveLeft (z : Input Symbol) : Input Symbol :=
  if z.atLeft then z else
    match z.left with
    | [] => { z with atLeft := true }
    | a :: l => ⟨l, a :: z.right, false⟩

def moveRight (z : Input Symbol) : Input Symbol :=
  if z.atLeft then { z with atLeft := false } else
    match z.right with
    | [] => z
    | a :: r => ⟨a :: z.left, r, false⟩

def move (z : Input Symbol) : SignType → Input Symbol
  | .neg => z.moveLeft
  | .zero => z
  | .pos => z.moveRight

structure Represents (z : Input Symbol) (input : List Symbol)
    (pos : Fin (input.length + 2)) : Prop where

  contents : z.left.reverse ++ z.right = input

  left_nil : z.atLeft = true → z.left = []

  pos_eq : pos.val = if z.atLeft then 0 else z.left.length + 1

theorem represents_init (input : List Symbol) :
    (init input).Represents input ⟨1, by omega⟩ := by
  constructor <;> simp [init]

namespace Represents

variable {z : Input Symbol} {input : List Symbol} {pos : Fin (input.length + 2)}

theorem length_eq (h : z.Represents input pos) :
    z.left.length + z.right.length = input.length := by
  simpa only [List.length_append, List.length_reverse] using congrArg List.length h.contents

theorem read_eq_getElem? (h : z.Represents input pos) :
    z.read = if pos.val = 0 then none else input[pos.val - 1]? := by
  rcases z with ⟨l, r, b⟩
  cases b with
  | false =>
    have hp : pos.val = l.length + 1 := h.pos_eq
    have hi : input = l.reverse ++ r := h.contents.symm
    simp [read, hp, hi, List.getElem?_append_right, List.head?_eq_getElem?]
  | true => simp [read, h.pos_eq]

theorem read_eq_inputSymbol {k : ℕ} {State : Type*} {cfg : Cfg k Symbol State input}
    (h : z.Represents input cfg.inputPos) : z.read = cfg.inputSymbol := by
  rw [h.read_eq_getElem?]
  unfold Cfg.inputSymbol
  have := cfg.inputPos.isLt
  split_ifs <;> grind

theorem moveLeft (h : z.Represents input pos) :
    z.moveLeft.Represents input (moveInputPos pos .neg) := by
  have hm := val_moveInputPos_eq pos .neg
  simp only [SignType.cast] at hm
  rcases z with ⟨l, r, b⟩
  cases b with
  | true =>
    refine ⟨h.contents, h.left_nil, ?_⟩
    have hp : pos.val = 0 := h.pos_eq
    change (moveInputPos pos .neg).val = 0
    omega
  | false =>
    cases l with
    | nil =>
      refine ⟨h.contents, ?_, ?_⟩
      · simp [Input.moveLeft]
      · have hp : pos.val = 1 := h.pos_eq
        change (moveInputPos pos .neg).val = 0
        omega
    | cons a l =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [Input.moveLeft, List.reverse_cons, List.append_assoc] using h.contents
      · simp [Input.moveLeft]
      · have hp : pos.val = (a :: l).length + 1 := h.pos_eq
        simp only [List.length_cons] at hp
        change (moveInputPos pos .neg).val = l.length + 1
        omega

theorem moveRight (h : z.Represents input pos) :
    z.moveRight.Represents input (moveInputPos pos .pos) := by
  have hm := val_moveInputPos_eq pos .pos
  simp only [SignType.cast] at hm
  have hlen := h.length_eq
  rcases z with ⟨l, r, b⟩
  change l.length + r.length = input.length at hlen
  cases b with
  | true =>
    have hl : l = [] := h.left_nil rfl
    subst l
    refine ⟨h.contents, ?_, ?_⟩
    · simp [Input.moveRight]
    · have hp : pos.val = 0 := h.pos_eq
      change (moveInputPos pos .pos).val = 1
      omega
  | false =>
    cases r with
    | nil =>
      refine ⟨h.contents, h.left_nil, ?_⟩
      have hp : pos.val = l.length + 1 := h.pos_eq
      simp only [List.length_nil, Nat.add_zero] at hlen
      change (moveInputPos pos .pos).val = l.length + 1
      omega
    | cons a r =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [Input.moveRight, List.reverse_cons, List.append_assoc] using h.contents
      · simp [Input.moveRight]
      · have hp : pos.val = l.length + 1 := h.pos_eq
        simp only [List.length_cons] at hlen
        change (moveInputPos pos .pos).val = l.length + 1 + 1
        omega

theorem move (h : z.Represents input pos) (d : SignType) :
    (z.move d).Represents input (moveInputPos pos d) := by
  cases d with
  | neg => exact h.moveLeft
  | zero =>
    change z.Represents input (moveInputPos pos 0)
    rwa [moveInputPos_zero]
  | pos => exact h.moveRight

end Represents
end Input
end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

@[ext] structure RawTape (Symbol : Type*) where

  head : Option Symbol

  left : List (Option Symbol)

  right : List (Option Symbol)
  deriving DecidableEq

namespace RawTape

variable {Symbol : Type*}

def init : RawTape Symbol := ⟨none, [], []⟩

instance : Inhabited (RawTape Symbol) := ⟨init⟩

def write (t : RawTape Symbol) (w : Option (Option Symbol)) : RawTape Symbol :=
  { t with head := w.getD t.head }

@[simp] theorem write_none (t : RawTape Symbol) : t.write none = t := rfl

@[simp] theorem head_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).head = w.getD t.head := rfl

def moveLeft (t : RawTape Symbol) : RawTape Symbol :=
  ⟨t.left.headD none, t.left.tail, t.head :: t.right⟩

def moveRight (t : RawTape Symbol) : RawTape Symbol :=
  ⟨t.right.headD none, t.head :: t.left, t.right.tail⟩

def step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) : RawTape Symbol :=
  match a.2 with
  | .neg => (t.write a.1).moveLeft
  | .zero => t.write a.1
  | .pos => (t.write a.1).moveRight

def read (t : RawTape Symbol) : ℤ → Option Symbol
  | .ofNat 0 => t.head
  | .ofNat (n + 1) => t.right.getD n none
  | .negSucc n => t.left.getD n none

def Represents (t : RawTape Symbol) (native : ℤ → Option Symbol) (pos : ℤ) : Prop :=
  ∀ z, t.read z = native (pos + z)

@[simp] theorem read_zero (t : RawTape Symbol) : t.read 0 = t.head := by simp [read]

@[simp] theorem read_init (z : ℤ) : (init : RawTape Symbol).read z = none := by
  cases z with
  | ofNat n => cases n <;> simp [read, init]
  | negSucc n => simp [read, init]

theorem read_write (t : RawTape Symbol) (w : Option (Option Symbol)) (z : ℤ) :
    (t.write w).read z = if z = 0 then w.getD t.head else t.read z := by
  cases z with
  | ofNat n => cases n <;> simp [read, write, add_eq_zero_iff_eq_neg]
  | negSucc n => simp [read, write]

theorem read_moveLeft (t : RawTape Symbol) (z : ℤ) :
    t.moveLeft.read z = t.read (z - 1) := by
  rcases t with ⟨h, l, r⟩
  cases z with
  | ofNat n =>
    cases n with
    | zero => cases l <;> rfl
    | succ n =>
      have he : (Int.ofNat (n + 1) : ℤ) - 1 = Int.ofNat n := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [he]
      cases n <;> rfl
  | negSucc n =>
    have he : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [he]
    cases l <;> rfl

theorem read_moveRight (t : RawTape Symbol) (z : ℤ) :
    t.moveRight.read z = t.read (z + 1) := by
  rcases t with ⟨h, l, r⟩
  cases z with
  | ofNat n =>
    have he : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [he]
    cases n <;> cases r <;> rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [he]
      rfl

theorem Represents.head {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.head = native pos := by
  simpa using h 0

theorem Represents.init : (init : RawTape Symbol).Represents (fun _ => none) 0 := by
  intro z
  exact read_init z

theorem Represents.write {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) (w : Option (Option Symbol)) :
    (t.write w).Represents (match w with
      | none => native
      | some s => Function.update native pos s) pos := by
  intro z
  rw [read_write]
  cases w with
  | none =>
    by_cases hz : z = 0
    · subst z; simpa using h 0
    · simpa [hz] using h z
  | some s =>
    by_cases hz : z = 0
    · subst z; simp
    · simpa [hz, show pos + z ≠ pos by omega] using h z

theorem Represents.moveLeft {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.moveLeft.Represents native (pos - 1) := by
  intro z
  rw [read_moveLeft, h]
  congr 1
  omega

theorem Represents.moveRight {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.moveRight.Represents native (pos + 1) := by
  intro z
  rw [read_moveRight, h]
  congr 1
  omega

theorem Represents.step {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) (a : Option (Option Symbol) × SignType) :
    (t.step a).Represents (match a.1 with
      | none => native
      | some s => Function.update native pos s) (pos + a.2) := by
  rcases a with ⟨w, d⟩
  cases w <;> cases d
  · simpa only [RawTape.step, SignType.cast, add_zero] using h.write none
  · simpa only [RawTape.step, SignType.cast, sub_eq_add_neg] using (h.write none).moveLeft
  · simpa only [RawTape.step, SignType.cast] using (h.write none).moveRight
  · simpa only [RawTape.step, SignType.cast, add_zero] using h.write (some _)
  · simpa only [RawTape.step, SignType.cast, sub_eq_add_neg] using (h.write (some _)).moveLeft
  · simpa only [RawTape.step, SignType.cast] using (h.write (some _)).moveRight

@[simp] theorem left_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).left = t.left := rfl

@[simp] theorem right_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).right = t.right := rfl

@[simp] theorem length_left_moveLeft (t : RawTape Symbol) :
    t.moveLeft.left.length = t.left.length - 1 := by simp [moveLeft]

@[simp] theorem length_right_moveLeft (t : RawTape Symbol) :
    t.moveLeft.right.length = t.right.length + 1 := rfl

@[simp] theorem length_left_moveRight (t : RawTape Symbol) :
    t.moveRight.left.length = t.left.length + 1 := rfl

@[simp] theorem length_right_moveRight (t : RawTape Symbol) :
    t.moveRight.right.length = t.right.length - 1 := by simp [moveRight]

theorem length_left_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).left.length = match a.2 with
      | .neg => t.left.length - 1
      | .zero => t.left.length
      | .pos => t.left.length + 1 := by
  rcases a with ⟨w, d⟩
  cases d <;> simp only [step, length_left_moveLeft, length_left_moveRight, left_write]

theorem length_right_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).right.length = match a.2 with
      | .neg => t.right.length + 1
      | .zero => t.right.length
      | .pos => t.right.length - 1 := by
  rcases a with ⟨w, d⟩
  cases d <;> simp only [step, length_right_moveLeft, length_right_moveRight, right_write]

def span (t : RawTape Symbol) : ℕ := t.left.length + t.right.length + 1

@[simp] theorem span_init : (init : RawTape Symbol).span = 1 := rfl

@[simp] theorem span_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).span = t.span := rfl

theorem span_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).span = t.span +
      if (a.2 = .neg ∧ t.left = []) ∨ (a.2 = .pos ∧ t.right = []) then 1 else 0 := by
  rcases a with ⟨w, d⟩
  cases d <;> cases hl : t.left <;> cases hr : t.right <;>
    simp [span, length_left_step, length_right_step, hl, hr,
      Nat.add_comm, Nat.add_left_comm]

theorem span_step_le (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).span ≤ t.span + 1 := by
  rw [span_step]
  split_ifs <;> omega

end RawTape

end Turing.MultiTapeTM.ToTM2

namespace Turing.TM2

open Stmt

variable {K : Type} {Γ : K → Type} {Λ State : Type}

def selectList [DecidableEq State] (values : List State)
    (table : State → Stmt Γ Λ State) : Stmt Γ Λ State :=
  values.foldr (fun value rest => TM2.Stmt.branch (fun state => decide (state = value)) (table value) rest)
    halt

theorem stepAux_selectList [DecidableEq State] [DecidableEq K]
    (values : List State) (table : State → Stmt Γ Λ State)
    (state : State) (store : ∀ s, List (Γ s)) (h : state ∈ values) :
    stepAux (selectList values table) state store = stepAux (table state) state store := by
  induction values with
  | nil => simp at h
  | cons value values ih =>
    simp only [selectList, List.foldr_cons, stepAux]
    by_cases heq : state = value
    · subst value
      simp
    · simp only [heq, decide_false, Bool.cond_false]
      exact ih (List.mem_of_ne_of_mem heq h)

open scoped Classical in

noncomputable def select [Fintype State] (table : State → Stmt Γ Λ State) : Stmt Γ Λ State :=
  selectList (Finset.univ.toList) table

theorem stepAux_select [Fintype State] [DecidableEq K]
    (table : State → Stmt Γ Λ State)
    (state : State) (store : ∀ s, List (Γ s)) :
    stepAux (select table) state store = stepAux (table state) state store := by
  classical
  exact stepAux_selectList _ _ _ _ (by simp)

end Turing.TM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

inductive Stack (k : ℕ) where
  | input | before | output | reversed
  | work (tape : Fin k) (right : Bool)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack k → Type
  | .work _ _ => Option Bool
  | _ => Bool

instance (s : Stack k) : Fintype (Alphabet s) := by
  cases s <;> unfold Alphabet <;> infer_instance

inductive Label where
  | run | clean | reverse
  deriving DecidableEq

instance : Fintype Label := ⟨{.run, .clean, .reverse}, by intro l; cases l <;> simp⟩

@[ext] structure Control (k : ℕ) (State : Type) where

  state : Option State

  atLeft : Bool

  head : Fin k → Option Bool

  symbol : Option Bool

  busy : Bool
  deriving Fintype

def initialControl (q : State) : Control k State :=
  ⟨some q, false, fun _ => none, none, false⟩

abbrev Statement (k : ℕ) (State : Type) :=
  TM2.Stmt (Alphabet (k := k)) Label (Control k State)

open TM2.Stmt

def writeWork (i : Fin k) (write : Option (Option Bool)) (next : Statement k State) :
    Statement k State :=
  load (fun v => { v with head := Function.update v.head i (write.getD (v.head i)) }) next

def moveWork (i : Fin k) (direction : SignType) (next : Statement k State) :
    Statement k State :=
  match direction with
  | .zero => next
  | .neg => push (.work i true) (fun v => v.head i)
      (pop (.work i false) (fun v a => { v with head := Function.update v.head i (a.getD none) })
        next)
  | .pos => push (.work i false) (fun v => v.head i)
      (pop (.work i true) (fun v a => { v with head := Function.update v.head i (a.getD none) })
        next)

def workAction (i : Fin k) (action : Option (Option Bool) × SignType)
    (next : Statement k State) : Statement k State :=
  writeWork i action.1 (moveWork i action.2 next)

def moveInput (direction : SignType) (next : Statement k State) : Statement k State :=
  match direction with
  | .zero => next
  | .neg => TM2.Stmt.branch (fun v => v.atLeft) next
      (pop .before (fun v a => { v with symbol := a })
        (TM2.Stmt.branch (fun v => v.symbol.isSome)
          (push .input (fun v => v.symbol.getD false) next)
          (load (fun v => { v with atLeft := true }) next)))
  | .pos => TM2.Stmt.branch (fun v => v.atLeft) (load (fun v => { v with atLeft := false }) next)
      (pop .input (fun v a => { v with symbol := a })
        (TM2.Stmt.branch (fun v => v.symbol.isSome)
          (push .before (fun v => v.symbol.getD false) next) next))

def action (a : Turing.Action k Bool State) : Statement k State :=
  (List.finRange k).foldr (fun i next => workAction i (a.workTapes i) next)
    (moveInput a.inputTape
      (a.output.elim id (fun b => push .reversed (fun _ => b))
        (load (fun v => { v with state := a.state, symbol := none, busy := false })
          (goto (fun _ => .run)))))

def auxiliaries (k : ℕ) : List (Stack k) :=
  [.input, .before] ++ (List.finRange k).flatMap (fun i => [.work i false, .work i true])

def discard (s : Stack k) (next : Statement k State) : Statement k State :=
  pop s (fun v a => { v with busy := v.busy || a.isSome }) next

def clean : Statement k State :=
  load (fun v => { v with busy := false })
    ((auxiliaries k).foldr discard
      (TM2.Stmt.branch (fun v => v.busy) (goto (fun _ => .clean)) (goto (fun _ => .reverse))))

def program [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State) :
    Label → Statement k State
  | .run => peek .input (fun v a => { v with symbol := a })
      (TM2.select fun v => match v.state with
        | none => goto (fun _ => .clean)
        | some q => action (transition q (if v.atLeft then none else v.symbol) v.head))
  | .clean => clean
  | .reverse => pop .reversed (fun v a => { v with symbol := a })
      (TM2.Stmt.branch (fun v => v.symbol.isSome)
        (push .output (fun v => v.symbol.getD false) (goto (fun _ => .reverse)))
        (load (fun _ => initialControl q₀) halt))

abbrev machine [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State) :
    FinTM2 where
  K := Stack k
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .run
  σ := Control k State
  initialState := initialControl q₀
  m := program q₀ transition

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

@[ext]
structure Data (k : ℕ) (State : Type) where

  state : Option State

  input : Input Bool

  work : Fin k → RawTape Bool

  output : List Bool

namespace Data

variable {k : ℕ} {State : Type}

def init (q₀ : State) (input : List Bool) : Data k State :=
  ⟨some q₀, Input.init input, fun _ => RawTape.init, []⟩

def step (d : Data k State) (a : Action k Bool State) : Data k State where
  state := a.state
  input := d.input.move a.inputTape
  work i := (d.work i).step (a.workTapes i)
  output := d.output ++ a.output.toList

noncomputable def totalStep (tm : MultiTapeTM k Bool State) (d : Data k State) : Data k State :=
  match d.state with
  | none => d
  | some q => d.step (tm.tr q d.input.read (fun i => (d.work i).head))

noncomputable def runFrom (tm : MultiTapeTM k Bool State) (d : Data k State) (t : ℕ) :
    Data k State :=
  (totalStep tm)^[t] d

noncomputable def run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    Data k State :=
  runFrom tm (init tm.q₀ input) t

structure Represents (d : Data k State) {sourceInput : List Bool}
    (cfg : Cfg k Bool State sourceInput) : Prop where

  state : d.state = cfg.state

  input : d.input.Represents sourceInput cfg.inputPos

  work : ∀ i, (d.work i).Represents (cfg.workTapes i) (cfg.workTapePos i)

  output : d.output = cfg.output

@[simp]
theorem runFrom_zero (tm : MultiTapeTM k Bool State) (d : Data k State) :
    runFrom tm d 0 = d := by rfl

theorem runFrom_succ (tm : MultiTapeTM k Bool State) (d : Data k State) (t : ℕ) :
    runFrom tm d (t + 1) = totalStep tm (runFrom tm d t) := by
  exact Function.iterate_succ_apply' _ _ _

@[simp]
theorem run_zero (tm : MultiTapeTM k Bool State) (input : List Bool) :
    run tm input 0 = init tm.q₀ input := by rfl

theorem run_succ (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    run tm input (t + 1) = totalStep tm (run tm input t) := by
  exact runFrom_succ _ _ _

theorem totalStep_of_halt (tm : MultiTapeTM k Bool State) {d : Data k State}
    (h : d.state = none) : totalStep tm d = d := by
  rw [totalStep, h]

theorem totalStep_of_state (tm : MultiTapeTM k Bool State) {d : Data k State} {q : State}
    (h : d.state = some q) :
    totalStep tm d = d.step (tm.tr q d.input.read (fun i => (d.work i).head)) := by
  rw [totalStep, h]

namespace Represents

variable {d : Data k State} {sourceInput : List Bool} {cfg : Cfg k Bool State sourceInput}

theorem init (q₀ : State) (input : List Bool) :
    (Data.init (k := k) q₀ input).Represents (Cfg.init q₀ input) :=
  ⟨rfl, Input.represents_init input, fun _ => RawTape.Represents.init, rfl⟩

theorem step (h : d.Represents cfg) (a : Action k Bool State) :
    (d.step a).Represents (a.apply cfg) :=
  ⟨rfl, h.input.move a.inputTape, fun i => (h.work i).step (a.workTapes i),
    congrArg (· ++ a.output.toList) h.output⟩

theorem totalStep (h : d.Represents cfg) (tm : MultiTapeTM k Bool State) :
    (Data.totalStep tm d).Represents (tm.step cfg) := by
  cases hs : d.state with
  | none =>
    rw [Data.totalStep_of_halt tm hs, tm.step_of_halt (h.state.symm.trans hs)]
    exact h
  | some q =>
    rw [Data.totalStep_of_state tm hs, tm.step_of_state (h.state.symm.trans hs)]
    have hi : d.input.read = cfg.inputSymbol := h.input.read_eq_inputSymbol
    have hw : (fun i => (d.work i).head) = cfg.workTapeSymbols :=
      funext fun i => (h.work i).head
    rw [hi, hw]
    exact h.step _

theorem runFrom (h : d.Represents cfg) (tm : MultiTapeTM k Bool State) (t : ℕ) :
    (Data.runFrom tm d t).Represents (tm.runFrom cfg t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Data.runFrom_succ, MultiTapeTM.runFrom, Function.iterate_succ_apply',
      ← MultiTapeTM.runFrom]
    exact ih.totalStep tm

end Represents

theorem represents_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).Represents (tm.runFrom (tm.initCfg input) t) :=
  (Represents.init tm.q₀ input).runFrom tm t

theorem input_length_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).input.left.length + (run tm input t).input.right.length = input.length :=
  (represents_run tm input t).input.length_eq

theorem output_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).output = (tm.runFrom (tm.initCfg input) t).output :=
  (represents_run tm input t).output

theorem state_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).state = (tm.runFrom (tm.initCfg input) t).state :=
  (represents_run tm input t).state

theorem output_prefix_step (d : Data k State) (a : Action k Bool State) :
    d.output <+: (d.step a).output :=
  ⟨a.output.toList, rfl⟩

theorem output_prefix_totalStep (tm : MultiTapeTM k Bool State) (d : Data k State) :
    d.output <+: (totalStep tm d).output := by
  cases hs : d.state with
  | none => rw [totalStep_of_halt tm hs]
  | some q => rw [totalStep_of_state tm hs]; exact output_prefix_step _ _

theorem output_prefix_run (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t u : ℕ} (h : t ≤ u) : (run tm input t).output <+: (run tm input u).output := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ u _ ih =>
    rw [run_succ]
    exact ih.trans (output_prefix_totalStep tm _)

theorem output_length_run_mono (tm : MultiTapeTM k Bool State) (input : List Bool) :
    Monotone (fun t => (run tm input t).output.length) :=
  fun _ _ h => (output_prefix_run tm input h).length_le

theorem run_eq_of_halt (tm : MultiTapeTM k Bool State) (input : List Bool) {t u : ℕ}
    (hle : t ≤ u) (hhalt : (run tm input t).state = none) :
    run tm input u = run tm input t := by
  induction u, hle using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [run_succ, ih, totalStep_of_halt tm hhalt]

theorem output_length_run_le_of_halt (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t : ℕ} (hhalt : (run tm input t).state = none) (u : ℕ) :
    (run tm input u).output.length ≤ (run tm input t).output.length := by
  rcases le_total u t with h | h
  · exact output_length_run_mono tm input h
  · rw [run_eq_of_halt tm input h hhalt]

theorem output_prefix_run_of_computes {tm : MultiTapeTM k Bool State}
    {input output : List Bool} (h : tm.Computes input output) (t : ℕ) :
    (run tm input t).output <+: output := by
  obtain ⟨u, hhalt, hout⟩ := h
  have hraw : (run tm input u).output = output := (output_run tm input u).trans hout
  rcases le_total t u with h | h
  · exact hraw ▸ output_prefix_run tm input h
  · rw [run_eq_of_halt tm input h ((state_run tm input u).trans hhalt), hraw]

theorem output_length_run_le_of_computes {tm : MultiTapeTM k Bool State}
    {input output : List Bool} (h : tm.Computes input output) (t : ℕ) :
    (run tm input t).output.length ≤ output.length :=
  (output_prefix_run_of_computes h t).length_le

end Data
end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

def control (d : Data k State) (symbol : Option Bool := none) (busy : Bool := false) :
    Control k State := ⟨d.state, d.input.atLeft, fun i => (d.work i).head, symbol, busy⟩

def store (d : Data k State) : (s : Stack k) → List (Alphabet s)
  | .input => d.input.right
  | .before => d.input.left
  | .output => []
  | .reversed => d.output.reverse
  | .work i false => (d.work i).left
  | .work i true => (d.work i).right

def encode (d : Data k State) : TM2.Cfg (Alphabet (k := k)) Label (Control k State) :=
  ⟨some .run, control d, store d⟩

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

def inputSymbol (d : Data k State) (direction : SignType) (scratch : Option Bool) : Option Bool :=
  if d.input.atLeft then scratch else
    match direction with
    | .zero => scratch
    | .neg => d.input.left.head?
    | .pos => d.input.right.head?

theorem stepAux_moveInput (d : Data k State) (direction : SignType)
    (next : Statement k State) (scratch : Option Bool) (busy : Bool) :
    TM2.stepAux (moveInput direction next) (control d scratch busy) (store d) =
      TM2.stepAux next
        (control { d with input := d.input.move direction } (inputSymbol d direction scratch) busy)
        (store { d with input := d.input.move direction }) := by
  classical
  rcases d with ⟨state, ⟨left, right, atLeft⟩, work, output⟩
  cases direction <;> cases atLeft
  all_goals try rfl
  all_goals cases left <;> cases right
  all_goals
    simp only [moveInput, TM2.stepAux, control, store, inputSymbol, Input.move, Input.moveLeft,
      Input.moveRight]
  all_goals simp only [Alphabet, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
    Option.isSome_none, Option.isSome_some, Bool.cond_true, Bool.cond_false,
    Option.getD_some, Bool.false_eq_true, ↓reduceIte]
  all_goals
    congr 1
    funext s
    cases s with
    | work i side => cases side <;> simp [Function.update, store]
    | output => simp only [Function.update, store]; rfl
    | _ => simp [Function.update, store]

theorem stepAux_finish (d : Data k State) (state : Option State) (output : Option Bool)
    (scratch : Option Bool) (busy : Bool) :
    TM2.stepAux
      (output.elim id (fun b => TM2.Stmt.push .reversed (fun _ => b))
        (TM2.Stmt.load (fun v => { v with state := state, symbol := none, busy := false })
          (TM2.Stmt.goto (fun _ => .run))))
      (control d scratch busy) (store d) =
      encode { d with state := state, output := d.output ++ output.toList } := by
  classical
  cases output with
  | none =>
    simp only [Option.elim, encode, Option.toList_none, List.append_nil]
    congr 1
  | some b =>
    simp only [Option.elim, TM2.stepAux, encode, Option.toList_some]
    congr 1
    funext s
    cases s with
    | work i side => cases side <;> simp [Function.update, store]
    | output => simp only [Function.update, store]; rfl
    | _ => simp [Function.update, store]

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

private theorem control_write (d : Data k State) (i : Fin k) (w : Option (Option Bool))
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with
      head := (Function.update (control d symbol busy).head i
        (w.getD ((control d symbol busy).head i))) }
      = control { d with work := Function.update d.work i ((d.work i).write w) } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i <;> simp [Function.update, control, RawTape.write, h]

private theorem store_write (d : Data k State) (i : Fin k) (w : Option (Option Bool)) :
    store { d with work := Function.update d.work i ((d.work i).write w) } = store d := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i <;> cases side <;> simp [store, RawTape.write, h]
  | _ => rfl

private theorem stepAux_writeWork (d : Data k State) (i : Fin k) (w : Option (Option Bool))
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (writeWork i w next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).write w) } symbol busy)
        (store { d with work := Function.update d.work i ((d.work i).write w) }) := by
  simp only [writeWork, TM2.stepAux, control_write, store_write]

private theorem control_moveLeft (d : Data k State) (i : Fin k)
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with head := (Function.update (control d symbol busy).head i
      (((store d (.work i false)).head?).getD none)) } =
      control { d with work := Function.update d.work i (d.work i).moveLeft } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i
  · subst j
    simp only [control, store, RawTape.moveLeft, List.headD_eq_head?_getD, Function.update_self]
  · simp only [control, store, RawTape.moveLeft, List.headD_eq_head?_getD, Function.update_of_ne h]

private theorem store_moveLeft (d : Data k State) (i : Fin k) :
    Function.update
      (Function.update (store d) (.work i true) ((d.work i).head :: (d.work i).right))
      (.work i false) (d.work i).left.tail =
      store { d with work := Function.update d.work i (d.work i).moveLeft } := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i
    · subst j; cases side <;> simp [Function.update, store, RawTape.moveLeft]
    · cases side <;> simp [Function.update, store, h]
  | _ => rfl

private theorem control_moveRight (d : Data k State) (i : Fin k)
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with head := (Function.update (control d symbol busy).head i
      (((store d (.work i true)).head?).getD none)) } =
      control { d with work := Function.update d.work i (d.work i).moveRight } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i
  · subst j
    simp only [control, store, RawTape.moveRight, List.headD_eq_head?_getD, Function.update_self]
  · simp only [control, store, RawTape.moveRight, List.headD_eq_head?_getD, Function.update_of_ne h]

private theorem store_moveRight (d : Data k State) (i : Fin k) :
    Function.update
      (Function.update (store d) (.work i false) ((d.work i).head :: (d.work i).left))
      (.work i true) (d.work i).right.tail =
      store { d with work := Function.update d.work i (d.work i).moveRight } := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i
    · subst j; cases side <;> simp [Function.update, store, RawTape.moveRight]
    · cases side <;> simp [Function.update, store, h]
  | _ => rfl

private theorem stepAux_moveWork (d : Data k State) (i : Fin k) (direction : SignType)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (moveWork i direction next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).step (none, direction)) }
          symbol busy)
        (store
          { d with work := Function.update d.work i ((d.work i).step (none, direction)) }) := by
  cases direction with
  | zero => simp [moveWork, RawTape.step, RawTape.write, Function.update_eq_self]
  | neg =>
    simp only [moveWork, TM2.stepAux]
    rw [Function.update_of_ne (by simp : Stack.work i false ≠ Stack.work i true)]
    change TM2.stepAux next
      { control d symbol busy with head := (Function.update (control d symbol busy).head i
        (((store d (.work i false)).head?).getD none)) }
      (Function.update
        (Function.update (store d) (.work i true) ((d.work i).head :: (d.work i).right))
        (.work i false) (d.work i).left.tail) = _
    rw [control_moveLeft, store_moveLeft]
    rfl
  | pos =>
    simp only [moveWork, TM2.stepAux]
    rw [Function.update_of_ne (by simp : Stack.work i true ≠ Stack.work i false)]
    change TM2.stepAux next
      { control d symbol busy with head := (Function.update (control d symbol busy).head i
        (((store d (.work i true)).head?).getD none)) }
      (Function.update
        (Function.update (store d) (.work i false) ((d.work i).head :: (d.work i).left))
        (.work i true) (d.work i).right.tail) = _
    rw [control_moveRight, store_moveRight]
    rfl

private theorem stepAux_workAction (d : Data k State) (i : Fin k)
    (a : Option (Option Bool) × SignType) (next : Statement k State)
    (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (workAction i a next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).step a) } symbol busy)
        (store { d with work := Function.update d.work i ((d.work i).step a) }) := by
  rw [workAction, stepAux_writeWork, stepAux_moveWork]
  cases a with | mk w direction =>
    cases direction <;> simp [RawTape.step, RawTape.write, Function.update_idem]

private def applyWorks (d : Data k State)
    (a : Fin k → Option (Option Bool) × SignType) (indices : List (Fin k)) : Data k State :=
  indices.foldl (fun d i => { d with work := Function.update d.work i ((d.work i).step (a i)) }) d

private theorem stepAux_workActions (indices : List (Fin k))
    (a : Fin k → Option (Option Bool) × SignType) (d : Data k State)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (indices.foldr (fun i next => workAction i (a i) next) next)
      (control d symbol busy) (store d) =
      TM2.stepAux next (control (applyWorks d a indices) symbol busy)
        (store (applyWorks d a indices)) := by
  induction indices generalizing d with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldr_cons, stepAux_workAction, ih]
    rfl

private theorem applyWorks_eq (indices : List (Fin k)) (h : indices.Nodup)
    (a : Fin k → Option (Option Bool) × SignType) (d : Data k State) :
    applyWorks d a indices =
      { d with work := fun i => if i ∈ indices then (d.work i).step (a i) else d.work i } := by
  induction indices generalizing d with
  | nil => simp [applyWorks]
  | cons i indices ih =>
    rw [List.nodup_cons] at h
    change applyWorks { d with work := Function.update d.work i ((d.work i).step (a i)) }
      a indices = _
    rw [ih h.2]
    apply Data.ext <;> try rfl
    funext j
    by_cases hj : j = i
    · subst j
      simp [h.1]
    · by_cases hmem : j ∈ indices <;> simp [hj, hmem]

private theorem stepAux_allWork (a : Fin k → Option (Option Bool) × SignType) (d : Data k State)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux ((List.finRange k).foldr (fun i next => workAction i (a i) next) next)
      (control d symbol busy) (store d) =
      TM2.stepAux next (control { d with work := fun i => (d.work i).step (a i) } symbol busy)
        (store { d with work := fun i => (d.work i).step (a i) }) := by
  rw [stepAux_workActions, applyWorks_eq _ (List.nodup_finRange k)]
  simp only [List.mem_finRange, ↓reduceIte]

theorem stepAux_action (d : Data k State) (a : Turing.Action k Bool State)
    (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (action a) (control d symbol busy) (store d) = encode (d.step a) := by
  rw [action, stepAux_allWork, stepAux_moveInput, stepAux_finish]
  rfl

theorem step_encode [Fintype State] (tm : MultiTapeTM k Bool State) (d : Data k State)
    {q : State} (hq : d.state = some q) :
    TM2.step (program tm.q₀ tm.tr) (encode d) = some (encode (Data.totalStep tm d)) := by
  simp only [encode, TM2.step, program, TM2.stepAux]
  rw [TM2.stepAux_select]
  change some (TM2.stepAux
    (match d.state with
    | none => TM2.Stmt.goto (fun _ => .clean)
    | some q => action (tm.tr q (if d.input.atLeft then none else d.input.right.head?)
        (fun i => (d.work i).head)))
    (control d d.input.right.head? false) (store d)) = _
  rw [hq, stepAux_action, Data.totalStep_of_state tm hq]
  rfl

theorem step_encode_halt [Fintype State] (tm : MultiTapeTM k Bool State) (d : Data k State)
    (hq : d.state = none) :
    TM2.step (program tm.q₀ tm.tr) (encode d) =
      some ⟨some .clean, control d d.input.right.head? false, store d⟩ := by
  simp only [encode, TM2.step, program, TM2.stepAux]
  rw [TM2.stepAux_select]
  simp only [control, hq, TM2.stepAux, store]

theorem encode_init [Fintype State] (tm : MultiTapeTM k Bool State) (input : List Bool) :
    encode (Data.init tm.q₀ input) = initList (machine tm.q₀ tm.tr) input := by
  apply congrArg (fun s =>
    (⟨some .run, initialControl tm.q₀, s⟩ : TM2.Cfg (Alphabet (k := k)) Label (Control k State)))
  funext s
  cases s with
  | work i b => cases b <;> rfl
  | _ => rfl

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State]

private theorem stepTotal_encode (tm : MultiTapeTM k Bool State) (d : Data k State)
    {q : State} (hq : d.state = some q) :
    TM2.stepTotal (program tm.q₀ tm.tr) (encode d) = encode (Data.totalStep tm d) :=
  Option.some.inj (step_encode tm d hq)

theorem stepTotal_encode_halt (tm : MultiTapeTM k Bool State) (d : Data k State)
    (hq : d.state = none) :
    TM2.stepTotal (program tm.q₀ tm.tr) (encode d) =
      ⟨some .clean, control d d.input.right.head? false, store d⟩ :=
  Option.some.inj (step_encode_halt tm d hq)

theorem iterate_encode (tm : MultiTapeTM k Bool State) (input : List Bool) {t : ℕ}
    (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    (TM2.stepTotal (program tm.q₀ tm.tr))^[i] (initList (machine tm.q₀ tm.tr) input) =
      encode (Data.run tm input i) := by
  induction i with
  | zero =>
    rw [Data.run_zero]
    exact (encode_init tm input).symm
  | succ i ih =>
    have hstep :
        (TM2.stepTotal (program tm.q₀ tm.tr))^[i + 1] (initList (machine tm.q₀ tm.tr) input) =
          TM2.stepTotal (program tm.q₀ tm.tr)
            ((TM2.stepTotal (program tm.q₀ tm.tr))^[i] (initList (machine tm.q₀ tm.tr) input)) :=
      Function.iterate_succ_apply' _ i _
    rw [hstep, ih (by omega)]
    have hn : (Data.run tm input i).state ≠ none := by
      rw [Data.state_run]
      exact ht.not_halted (by omega)
    cases hq : (Data.run tm input i).state with
    | none => exact False.elim (hn hq)
    | some q => rw [stepTotal_encode tm _ hq, Data.run_succ]

private theorem partial_iterate_encode (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t : ℕ} (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    (fun c => c.bind (machine tm.q₀ tm.tr).step)^[i]
      (some (initList (machine tm.q₀ tm.tr) input)) = some (encode (Data.run tm input i)) := by
  induction i with
  | zero =>
    rw [Data.run_zero]
    exact congrArg some (encode_init tm input).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hn : (Data.run tm input i).state ≠ none := by
      rw [Data.state_run]
      exact ht.not_halted (by omega)
    cases hq : (Data.run tm input i).state with
    | none => exact False.elim (hn hq)
    | some q =>
      change TM2.step (program tm.q₀ tm.tr) (encode (Data.run tm input i)) = _
      rw [step_encode tm _ hq, Data.run_succ]

def prefixEvals (tm : MultiTapeTM k Bool State) (input : List Bool) {t : ℕ}
    (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step
      (initList (machine tm.q₀ tm.tr) input) (some (encode (Data.run tm input i))) i :=
  ⟨⟨i, partial_iterate_encode tm input ht hi⟩, le_rfl⟩

end

end Turing.MultiTapeTM.ToTM2

namespace StateTransition.EvalsToInTime

def cons {α : Type} {f : α → Option α} {a b c : α} {n : ℕ}
    (hs : f a = some b) (h : EvalsToInTime f b (some c) n) :
    EvalsToInTime f a (some c) (n + 1) where
  steps := h.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[h.steps] (f a) = some c
    rw [hs]
    exact h.evals_in_steps
  steps_le_m := Nat.add_le_add_right h.steps_le_m 1

def mono {α : Type} {f : α → Option α} {a c : α} {m n : ℕ}
    (h : EvalsToInTime f a (some c) m) (hmn : m ≤ n) :
    EvalsToInTime f a (some c) n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

end StateTransition.EvalsToInTime

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

@[simp] theorem mem_auxiliaries (s : Stack k) :
    s ∈ auxiliaries k ↔ s ≠ .output ∧ s ≠ .reversed := by
  cases s with
  | work i b => cases b <;> simp [auxiliaries]
  | _ => simp [auxiliaries]

theorem auxiliaries_nodup (k : ℕ) : (auxiliaries k).Nodup := by
  have hp : List.Pairwise (Function.onFun List.Disjoint
      (fun i : Fin k => [Stack.work i false, Stack.work i true])) (List.finRange k) := by
    apply (List.nodup_finRange k).imp
    intro i j hij
    simp [Function.onFun, List.disjoint_left, hij]
  simpa [auxiliaries, List.nodup_append, List.nodup_flatMap, List.disjoint_left] using hp

private def poppedStore (ss : List (Stack k)) (store : ∀ s : Stack k, List (Alphabet s)) :
    ∀ s : Stack k, List (Alphabet s) :=
  fun s => if s ∈ ss then (store s).tail else store s

private theorem poppedStore_cons (s : Stack k) (ss : List (Stack k))
    (store : ∀ s : Stack k, List (Alphabet s)) (h : s ∉ ss) :
    poppedStore ss (Function.update store s (store s).tail) = poppedStore (s :: ss) store := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [poppedStore, h]
  · simp [poppedStore, ht]

private theorem any_update (s : Stack k) (ss : List (Stack k))
    (store : ∀ s : Stack k, List (Alphabet s)) (h : s ∉ ss) :
    ss.any (fun t => ((Function.update store s (store s).tail) t).head?.isSome) =
      ss.any (fun t => (store t).head?.isSome) := by
  induction ss with
  | nil => rfl
  | cons t ss ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.any_cons, Function.update_of_ne (Ne.symm h.1), ih h.2]

private theorem stepAux_discard (ss : List (Stack k)) (hss : ss.Nodup)
    (next : Statement k State) (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux (ss.foldr discard next) v store =
      TM2.stepAux next
        { v with busy := v.busy || ss.any (fun s => (store s).head?.isSome) }
        (poppedStore ss store) := by
  induction ss generalizing v store with
  | nil =>
    have hs : poppedStore [] store = store := by funext s; simp [poppedStore]
    simp only [List.foldr_nil, List.any_nil, Bool.or_false, hs]
  | cons s ss ih =>
    rw [List.nodup_cons] at hss
    simp only [List.foldr_cons, discard, TM2.stepAux]
    rw [ih hss.2, poppedStore_cons s ss store hss.1, any_update s ss store hss.1]
    simp [Bool.or_assoc]

def auxiliaryLength (store : ∀ s : Stack k, List (Alphabet s)) : ℕ :=
  ∑ s : Stack k, if s ∈ auxiliaries k then (store s).length else 0

def totalStackLength (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State)) : ℕ :=
  ∑ s : Stack k, (cfg.stk s).length

theorem totalStackLength_eq (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State)) :
    totalStackLength cfg = auxiliaryLength cfg.stk +
      (cfg.stk .reversed).length + (cfg.stk .output).length := by
  classical
  calc
    _ = ∑ s : Stack k, ((if s ∈ auxiliaries k then (cfg.stk s).length else 0) +
        (if s = .reversed then (cfg.stk s).length else 0) +
        (if s = .output then (cfg.stk s).length else 0)) := by
      apply Finset.sum_congr rfl
      intro s hs
      cases s <;> simp
    _ = _ := by simp [auxiliaryLength, Finset.sum_add_distrib]

private def auxiliaryBusy (store : ∀ s : Stack k, List (Alphabet s)) : Bool :=
  (auxiliaries k).any (fun s => (store s).head?.isSome)

private theorem stepAux_clean (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux clean v store =
      ⟨some (if auxiliaryBusy store then .clean else .reverse),
        { v with busy := auxiliaryBusy store }, poppedStore (auxiliaries k) store⟩ := by
  simp only [clean, TM2.stepAux]
  rw [stepAux_discard _ (auxiliaries_nodup k)]
  simp only [Bool.false_or, TM2.stepAux]
  simp only [auxiliaryBusy]
  by_cases hb : (auxiliaries k).any (fun s => (store s).head?.isSome) = true
  · simp only [hb, Bool.cond_true, ↓reduceIte]
  · have hf := Bool.eq_false_iff.mpr hb
    simp only [hf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]

private theorem auxiliaryBusy_eq_false_iff (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryBusy store = false ↔ ∀ s ∈ auxiliaries k, store s = [] := by
  simp [auxiliaryBusy, List.any_eq_false]

theorem auxiliaryLength_eq_zero_iff (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryLength store = 0 ↔ ∀ s ∈ auxiliaries k, store s = [] := by
  simp [auxiliaryLength, Finset.sum_eq_zero_iff]

private theorem auxiliaryLength_popped_le (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryLength (poppedStore (auxiliaries k) store) ≤ auxiliaryLength store := by
  apply Finset.sum_le_sum
  intro s hs
  by_cases h : s ∈ auxiliaries k
  · simp only [poppedStore, h, ↓reduceIte, List.length_tail]
    exact Nat.sub_le _ _
  · simp [h]

private theorem auxiliaryLength_popped_lt (store : ∀ s : Stack k, List (Alphabet s))
    (hb : auxiliaryBusy store = true) :
    auxiliaryLength (poppedStore (auxiliaries k) store) < auxiliaryLength store := by
  have hex : ∃ s, s ∈ auxiliaries k ∧ store s ≠ [] := by
    by_contra! h
    have := (auxiliaryBusy_eq_false_iff store).2 h
    simp [hb] at this
  obtain ⟨s, hs, hne⟩ := hex
  apply Finset.sum_lt_sum
  · intro t ht
    by_cases h : t ∈ auxiliaries k
    · simp only [poppedStore, h, ↓reduceIte, List.length_tail]
      exact Nat.sub_le _ _
    · simp [h]
  · refine ⟨s, Finset.mem_univ s, ?_⟩
    simp only [poppedStore, hs, ↓reduceIte, List.length_tail]
    have : 0 < (store s).length := List.length_pos_iff.mpr hne
    omega

private theorem poppedStore_eq_of_not_busy (store : ∀ s : Stack k, List (Alphabet s))
    (hb : auxiliaryBusy store = false) : poppedStore (auxiliaries k) store = store := by
  funext s
  by_cases h : s ∈ auxiliaries k
  · simp [poppedStore, h, (auxiliaryBusy_eq_false_iff store).mp hb s h]
  · simp [poppedStore, h]

variable [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State)

private theorem stepAux_reverse (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux (program q₀ transition .reverse) v store =
      match store .reversed with
      | [] => ⟨none, initialControl q₀, Function.update store .reversed []⟩
      | b :: bs => ⟨some .reverse, { v with symbol := some b },
          Function.update (Function.update store .reversed bs) .output (b :: store .output)⟩ := by
  cases h : store .reversed with
  | nil => simp [program, TM2.stepAux, h, Option.isSome, Option.getD]
  | cons b bs =>
    simp only [program, TM2.stepAux, h, List.head?_cons, List.tail_cons,
      Option.isSome, Bool.cond_true]
    rfl

private theorem stepAux_reverse_nil (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s))
    (ha : ∀ s ∈ auxiliaries k, store s = []) (hr : store .reversed = []) :
    TM2.stepAux (program q₀ transition .reverse) v store =
      haltList (machine q₀ transition) (store .output) := by
  rw [stepAux_reverse, hr]
  change TM2.Cfg.mk none (initialControl q₀) _ = TM2.Cfg.mk none (initialControl q₀) _
  congr 1
  funext s
  cases s with
  | input => simp [machine, ha .input (by simp)]
  | before => simp [machine, ha .before (by simp)]
  | output => rfl
  | reversed => simp [machine]
  | work i b => simp [machine, ha (.work i b) (by simp)]

private def reverseEvals (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s))
    (ha : ∀ s ∈ auxiliaries k, store s = []) :
    StateTransition.EvalsToInTime (TM2.step (program q₀ transition))
      ⟨some .reverse, v, store⟩
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (store .reversed).reverse (store .output))))
      ((store .reversed).length + 1) := by
  cases hr : store .reversed with
  | nil =>
    have hs : (TM2.step (program q₀ transition)) ⟨some .reverse, v, store⟩ =
        some (haltList (machine q₀ transition) (store .output)) := by
      change some (TM2.stepAux (program q₀ transition .reverse) v store) = _
      exact congrArg some (stepAux_reverse_nil q₀ transition v store ha hr)
    change StateTransition.EvalsToInTime _ _
      (some (haltList (machine q₀ transition) (store .output))) 1
    exact .cons hs (.refl _ _)
  | cons b bs =>
    let store' := Function.update (Function.update store .reversed bs) .output (b :: store .output)
    have ha' : ∀ s ∈ auxiliaries k, store' s = [] := by
      intro s hs
      have hne := (mem_auxiliaries s).mp hs
      simpa only [store', Function.update_of_ne hne.1, Function.update_of_ne hne.2] using ha s hs
    have hs : (TM2.step (program q₀ transition)) ⟨some .reverse, v, store⟩ =
        some ⟨some .reverse, { v with symbol := some b }, store'⟩ := by
      change some (TM2.stepAux (program q₀ transition .reverse) v store) = _
      rw [stepAux_reverse, hr]
    have hrec := reverseEvals { v with symbol := some b } store' ha'
    have hrev : store' .reversed = bs := by simp [store']
    have hout : store' .output = b :: store .output := by
      dsimp only [store']
      exact Function.update_self _ _ _
    rw [hrev, hout] at hrec
    rw [List.reverse_cons]
    have hw : List.append (α := Bool) (bs.reverse ++ [b]) (store .output) =
        List.append (α := Bool) bs.reverse (b :: store .output) :=
      List.append_assoc (α := Bool) bs.reverse [b] (store .output)
    rw [hw]
    change StateTransition.EvalsToInTime _ _ _ (bs.length + 1 + 1)
    exact .cons hs hrec
termination_by (store .reversed).length
decreasing_by simp_wf; rw [hr]; exact Nat.lt_succ_self _

private def cleanEvals (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    StateTransition.EvalsToInTime (TM2.step (program q₀ transition))
      ⟨some .clean, v, store⟩
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (store .reversed).reverse (store .output))))
      (auxiliaryLength store + (store .reversed).length + 2) := by
  cases hb : auxiliaryBusy store with
  | false =>
    have ha := (auxiliaryBusy_eq_false_iff store).mp hb
    have hs : (TM2.step (program q₀ transition)) ⟨some .clean, v, store⟩ =
        some ⟨some .reverse, { v with busy := false }, store⟩ := by
      change some (TM2.stepAux clean v store) = _
      rw [stepAux_clean, hb, poppedStore_eq_of_not_busy store hb]
      rfl
    exact (StateTransition.EvalsToInTime.cons hs (reverseEvals q₀ transition _ store ha)).mono
      (by omega)
  | true =>
    let store' := poppedStore (auxiliaries k) store
    have hrev : store' .reversed = store .reversed := by simp [store', poppedStore]
    have hout : store' .output = store .output := by simp [store', poppedStore]
    have hs : (TM2.step (program q₀ transition)) ⟨some .clean, v, store⟩ =
        some ⟨some .clean, { v with busy := true }, store'⟩ := by
      change some (TM2.stepAux clean v store) = _
      rw [stepAux_clean, hb]
      rfl
    have hrec := cleanEvals { v with busy := true } store'
    rw [hrev, hout] at hrec
    have hlt := auxiliaryLength_popped_lt store hb
    exact (StateTransition.EvalsToInTime.cons hs hrec).mono (by dsimp only [store'] at *; omega)
termination_by auxiliaryLength store
decreasing_by exact auxiliaryLength_popped_lt store hb

def cleanupEvals (cfg : (machine q₀ transition).Cfg) (hl : cfg.l = some .clean) :
    StateTransition.EvalsToInTime (machine q₀ transition).step cfg
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (cfg.stk .reversed).reverse (cfg.stk .output))))
      (auxiliaryLength cfg.stk + (cfg.stk .reversed).length + 2) := by
  cases cfg with | mk l v store =>
    cases hl
    exact cleanEvals q₀ transition v store

end
end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

private def stackEquiv (k : ℕ) : Stack k ≃ ((Bool ⊕ Bool) ⊕ Fin k × Bool) where
  toFun
    | .input => .inl (.inl false)
    | .before => .inl (.inl true)
    | .output => .inl (.inr false)
    | .reversed => .inl (.inr true)
    | .work i b => .inr (i, b)
  invFun
    | .inl (.inl false) => .input
    | .inl (.inl true) => .before
    | .inl (.inr false) => .output
    | .inl (.inr true) => .reversed
    | .inr (i, b) => .work i b
  left_inv s := by cases s with | work i b => cases b <;> rfl | _ => rfl
  right_inv s := by
    rcases s with ((b | b) | ⟨i, b⟩) <;> cases b <;> rfl

private theorem sum_stack (f : Stack k → ℕ) :
    ∑ s, f s = f .input + f .before + f .output + f .reversed +
      ∑ i, (f (.work i false) + f (.work i true)) := by
  rw [← (stackEquiv k).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, stackEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk]
  simp [add_comm, add_assoc]

private theorem totalStackLength_encode (d : Data k State) :
    totalStackLength (encode d) = d.input.left.length + d.input.right.length +
      (∑ i, ((d.work i).left.length + (d.work i).right.length)) + d.output.length := by
  rw [totalStackLength, sum_stack]
  simp only [encode, store, List.length_nil, List.length_reverse]
  omega

private theorem auxiliaryLength_store (d : Data k State) :
    auxiliaryLength (store d) = d.input.left.length + d.input.right.length +
      ∑ i, ((d.work i).left.length + (d.work i).right.length) := by
  have h := totalStackLength_encode d
  rw [totalStackLength_eq] at h
  simp only [encode, store, List.length_reverse, List.length_nil, Nat.add_zero] at h
  omega

private theorem auxiliaryLength_run_time_le (tm : MultiTapeTM k Bool State)
    (input : List Bool) (t : ℕ) :
    auxiliaryLength (store (Data.run tm input t)) ≤ input.length + k * (t + 1) := by
  rw [auxiliaryLength_store, Data.input_length_run]
  have hlocal (i : Fin k) : ((Data.run tm input t).work i).left.length +
      ((Data.run tm input t).work i).right.length ≤ t := by
    induction t with
    | zero => simp [Data.run_zero, Data.init, RawTape.init]
    | succ t ih =>
      rw [Data.run_succ]
      let q := Data.run tm input t
      change ((Data.totalStep tm q).work i).left.length +
        ((Data.totalStep tm q).work i).right.length ≤ t + 1
      cases hs : q.state with
      | none =>
        rw [Data.totalStep_of_halt tm hs]
        exact ih.trans (Nat.le_succ t)
      | some st =>
        rw [Data.totalStep_of_state tm hs]
        let a := tm.tr st q.input.read (fun i => (q.work i).head)
        have h := RawTape.span_step_le (q.work i) (a.workTapes i)
        change ((q.work i).step (a.workTapes i)).left.length +
          ((q.work i).step (a.workTapes i)).right.length ≤ t+1
        dsimp only [RawTape.span] at h
        change (q.work i).left.length + (q.work i).right.length ≤ t at ih
        omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_left k (Nat.le_succ t))) _

private theorem output_run_of_halt (tm : MultiTapeTM k Bool State) {input output : List Bool}
    (hc : tm.Computes input output) {t : ℕ} (ht : (Data.run tm input t).state = none) :
    (Data.run tm input t).output = output := by
  obtain ⟨u, hu, hout⟩ := hc
  have hou : (Data.run tm input u).output = output := (Data.output_run tm input u).trans hout
  rcases le_total t u with htu | hut
  · rwa [Data.run_eq_of_halt tm input htu ht] at hou
  · rw [Data.run_eq_of_halt tm input hut ((Data.state_run tm input u).trans hu), hou]

def outputsInTime [Fintype State] (tm : MultiTapeTM k Bool State)
    {input output : List Bool} {t : ℕ} (hc : tm.Computes input output)
    (ht : tm.RunsInTime input t) :
    TM2OutputsInTime (machine tm.q₀ tm.tr) input (some output)
      (input.length + (k + 1) * (t + 1) + output.length + 3) := by
  classical
  let hex := exists_haltsAt (runsInTime_iff_halted.mp ht)
  let u := hex.choose
  have hu := hex.choose_spec
  let d := Data.run tm input u
  have hd : d.state = none := (Data.state_run tm input u).trans hu.2.halted
  have ho : d.output = output := output_run_of_halt tm hc hd
  let cfg : (machine tm.q₀ tm.tr).Cfg :=
    ⟨some .clean, control d d.input.right.head? false, store d⟩
  have hstep : (machine tm.q₀ tm.tr).step (encode d) = some cfg := step_encode_halt tm d hd
  have hclean := cleanupEvals tm.q₀ tm.tr cfg rfl
  have htail := StateTransition.EvalsToInTime.cons hstep hclean
  change StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step (encode d)
    (some (haltList (machine tm.q₀ tm.tr) (d.output.reverse.reverse ++ [])))
    (auxiliaryLength (store d) + d.output.reverse.length + 2 + 1) at htail
  have htail' : StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step (encode d)
      (some (haltList (machine tm.q₀ tm.tr) output))
      (auxiliaryLength (store d) + d.output.length + 3) := by
    simpa only [cfg, store, List.reverse_reverse, List.append_nil, List.length_reverse,
      Nat.add_assoc, Nat.reduceAdd, ho] using htail
  have hresult := StateTransition.EvalsToInTime.trans (machine tm.q₀ tm.tr).step
    u (auxiliaryLength (store d) + d.output.length + 3) _ _ _
    (prefixEvals tm input hu.2 le_rfl) htail'
  refine hresult.mono ?_
  have ha := auxiliaryLength_run_time_le tm input u
  have hm : k * (u + 1) ≤ k * (t + 1) := Nat.mul_le_mul_left k (by omega)
  dsimp only [d] at *
  rw [ho]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

def outputs [Fintype State] (tm : MultiTapeTM k Bool State) {input output : List Bool}
    (hc : tm.Computes input output) : TM2Outputs (machine tm.q₀ tm.tr) input (some output) :=
  (outputsInTime tm hc (runsInTime_iff_halted.mpr hc.choose_spec.1)).toTM2Outputs

end

end Turing.MultiTapeTM.ToTM2

namespace RamanujanLiftTower136.Tower.LA

open Turing

section BdGeneric

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}

def bd_pushCount : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => bd_pushCount q + 1
  | .peek _ _ q => bd_pushCount q
  | .pop _ _ q => bd_pushCount q
  | .load _ q => bd_pushCount q
  | .branch _ q₁ q₂ => max (bd_pushCount q₁) (bd_pushCount q₂)
  | .goto _ => 0
  | .halt => 0

theorem bd_sum_update_le (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) (n : ℕ)
    (h : l.length ≤ (S k).length + n) :
    ∑ j, (Function.update S k l j).length ≤ ∑ j, (S j).length + n := by
  calc ∑ j, (Function.update S k l j).length
      ≤ ∑ j, ((S j).length + if j = k then n else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = k
        · subst hj; simpa using h
        · simp [Function.update_of_ne hj, hj]
    _ = ∑ j, (S j).length + n := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

theorem bd_stepAux_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ∑ j, ((TM2.stepAux q v S).stk j).length ≤ ∑ j, (S j).length + bd_pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, bd_pushCount]
    have h1 := bd_sum_update_le S k (f v :: S k) 1 (by simp)
    have h2 := ih v (Function.update S k (f v :: S k))
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, bd_pushCount]
    exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, bd_pushCount]
    have h1 := bd_sum_update_le S k (S k).tail 0 (by simp)
    have h2 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    omega
  | load a q ih =>
    simp only [TM2.stepAux, bd_pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, bd_pushCount]
    cases f v
    · simp only [cond_false]; have := ih₂ v S; omega
    · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, bd_pushCount]
  | halt => simp [TM2.stepAux, bd_pushCount]

end BdGeneric

noncomputable def bd_P (M : FinTM2) : ℕ :=
  letI : Fintype M.Λ := M.ΛFin
  letI : DecidableEq M.K := M.kDecidableEq
  Finset.univ.sup fun l => bd_pushCount (M.m l)

theorem bd_step_le (M : FinTM2) {c c' : M.Cfg} (h : M.step c = some c') :
    letI : Fintype M.K := M.kFin
    (∑ k, (c'.stk k).length) ≤ (∑ k, (c.stk k).length) + bd_P M := by
  letI : Fintype M.K := M.kFin
  letI : DecidableEq M.K := M.kDecidableEq
  letI : Fintype M.Λ := M.ΛFin
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    injection h with h
    subst h
    have h1 := bd_stepAux_le (M.m l) v S
    have h2 : bd_pushCount (M.m l) ≤ bd_P M :=
      Finset.le_sup (f := fun l => bd_pushCount (M.m l)) (Finset.mem_univ l)
    exact h1.trans (Nat.add_le_add_left h2 _)

theorem bd_iterate_le (M : FinTM2) (input : List (M.Γ M.k₀)) :
    letI : Fintype M.K := M.kFin
    ∀ (s : ℕ) (c : M.Cfg),
      (fun q : Option M.Cfg => q.bind M.step)^[s] (some (Turing.initList M input)) = some c →
      (∑ k, (c.stk k).length) ≤ input.length + s * bd_P M := by
  letI : Fintype M.K := M.kFin
  intro s
  induction s with
  | zero =>
    intro c hc
    simp only [Function.iterate_zero, id, Option.some.injEq] at hc
    subst hc
    rw [Finset.sum_eq_single M.k₀]
    · simp [initList]
    · intro b _ hb
      simp [initList, hb]
    · simp
  | succ s ih =>
    intro c hc
    rw [Function.iterate_succ_apply'] at hc
    cases hs : (fun q : Option M.Cfg => q.bind M.step)^[s] (some (Turing.initList M input)) with
    | none => rw [hs] at hc; cases hc
    | some c' =>
      rw [hs] at hc
      have h1 := ih c' hs
      have h2 := bd_step_le M (c := c') (c' := c) hc
      rw [Nat.succ_mul]; omega

end RamanujanLiftTower136.Tower.LA

namespace RamanujanLiftTower136.Tower.LA

open Turing

theorem bd_iter_le_of_evals (M : FinTM2) {a : M.Cfg} {out : List (M.Γ M.k₁)} {m : ℕ}
    (h : StateTransition.EvalsToInTime M.step a (some (haltList M out)) m) (s : ℕ) (c : M.Cfg)
    (hc : (fun q : Option M.Cfg => q.bind M.step)^[s] (some a) = some c) : s ≤ m := by
  refine le_trans ?_ h.steps_le_m
  by_contra hlt
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 + h.steps := ⟨s - 1 - h.steps, by omega⟩
  have he : (fun q : Option M.Cfg => q.bind M.step)^[h.steps] (some a) =
      some (haltList M out) := h.evals_in_steps
  rw [Function.iterate_add_apply, Function.iterate_add_apply, he] at hc
  have h1 : (fun q : Option M.Cfg => q.bind M.step)^[1] (some (haltList M out)) = none := rfl
  rw [h1] at hc
  have h2 : ∀ r, (fun q : Option M.Cfg => q.bind M.step)^[r] none = none := fun r =>
    Function.iterate_fixed (f := fun q : Option M.Cfg => q.bind M.step) rfl r
  rw [h2] at hc
  cases hc

open Turing.MultiTapeTM

theorem bridge {f : List Bool → List Bool} {d e : ℕ}
    (h : ComputableTidilyInDegree f encBits encBits d e) (he : e ≤ d)
    (hd : 1 ≤ d := by norm_num) :
    ∃ (tm : Turing.FinTM2) (iA : tm.Γ tm.k₀ ≃ Bool) (oA : tm.Γ tm.k₁ ≃ Bool) (c : ℕ),
      0 < c ∧ finiteAlphabet tm ∧
      (∀ w : List Bool, Nonempty (Turing.TM2OutputsInTime tm (w.map iA.symm)
        (some ((f w).map oA.symm)) (c * (w.length + 1) ^ d))) ∧
      (∀ w : List Bool, stackSpace tm (w.map iA.symm) (c * (w.length + 1) ^ d)) := by
  obtain ⟨⟨t, s, ⟨ct, hct⟩, _, k, State, hfin, tm, htm⟩, _⟩ := h
  letI : Fintype State := Fintype.ofFinite State
  let M := ToTM2.machine tm.q₀ tm.tr
  let P := bd_P M
  let cT := 1 + (k + 1) * (ct + 1) + ct + 3
  have hcT : 0 < cT := by omega

  have hrun : ∀ w : List Bool, Nonempty (TM2OutputsInTime M w (some (f w))
      (cT * (w.length + 1) ^ d)) := by
    intro w
    have hw : tm.ComputesTidilyInTimeAndSpace w (f w) (t w) (s w) := htm w
    have hout : (f w).length ≤ t w := hw.length_output_le
    have hcs := hw.computesInTimeAndSpace
    have hr := ToTM2.outputsInTime tm hcs.1 hcs.2.1
    refine ⟨hr.mono ?_⟩
    have ht : t w ≤ ct * (w.length + 1) ^ d := hct w
    have hX : w.length + 1 ≤ (w.length + 1) ^ d := by
      calc w.length + 1 = (w.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (w.length + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd
    generalize (w.length + 1) ^ d = X at ht hX ⊢
    have h1 : (k + 1) * (t w + 1) ≤ (k + 1) * ((ct + 1) * X) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : cT * X = X + (k + 1) * ((ct + 1) * X) + ct * X + 3 * X := by
      simp only [cT]; ring
    rw [h2]
    omega
  refine ⟨M, Equiv.refl Bool, Equiv.refl Bool, cT * (P + 1), Nat.mul_pos hcT (Nat.succ_pos _),
    fun s => (inferInstance : Finite (ToTM2.Alphabet s)), ?_, ?_⟩
  · intro w
    obtain ⟨hr⟩ := hrun w
    refine ⟨?_⟩
    change TM2OutputsInTime M (List.map id w) (some (List.map id (f w))) _
    rw [List.map_id, List.map_id]
    exact hr.mono (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · intro w
    obtain ⟨hr⟩ := hrun w
    change stackSpace M (List.map id w) _
    rw [List.map_id]
    intro n cfg hcfg
    have h1 := bd_iterate_le M w n cfg hcfg
    have h2 := bd_iter_le_of_evals M hr n cfg hcfg
    have hX : w.length + 1 ≤ (w.length + 1) ^ d := by
      calc w.length + 1 = (w.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (w.length + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd
    change (∑ k, (cfg.stk k).length) ≤ w.length + n * P at h1
    change n ≤ cT * (w.length + 1) ^ d at h2
    change _ ≤ cT * (P + 1) * (w.length + 1) ^ d
    generalize (w.length + 1) ^ d = X at h2 hX ⊢
    have h3 : n * P ≤ cT * X * P := Nat.mul_le_mul_right _ h2
    have h4 : X ≤ cT * X := Nat.le_mul_of_pos_left _ hcT
    have h5 : cT * (P + 1) * X = cT * X + cT * X * P := by ring
    rw [h5]
    omega

end RamanujanLiftTower136.Tower.LA


namespace RamanujanLiftTower136.Tower.LA

theorem ef_bits_length (w x : ℕ) : (bits w x).length = w := by
  simp [bits]

theorem ef_intCode_length (x : ℤ) : (intCode x).length = 2 * bitLength x.natAbs + 2 := by
  simp [intCode, natCode, ef_bits_length]
  omega

theorem ef_coefficientBound_le (p : ℕ) (hp : 1 ≤ p) : coefficientBound p ≤ 21 * p := by
  unfold coefficientBound
  rw [Nat.ceil_le]
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : Real.sqrt p ≤ p := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hs1 : 1 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hss : Real.sqrt (Real.sqrt p) ≤ Real.sqrt p := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  push_cast
  linarith

open Classical in
theorem ef_mem_box {p : ℕ} {m : Fin 8 → ℤ} (hm : m ∈ labels p) (s : Fin 8) :
    (m s).natAbs ≤ coefficientBound p := by
  unfold labels at hm
  rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter] at hm
  obtain ⟨hb, -⟩ := hm
  unfold coordinateBox at hb
  rw [Finset.mem_image] at hb
  obtain ⟨v, -, rfl⟩ := hb
  have := (v s).isLt
  dsimp only
  omega

theorem ef_bitLength_le {x p : ℕ} (hp : 1 ≤ p) (hx : x ≤ 21 * p) :
    bitLength x ≤ bitLength p + 5 := by
  unfold bitLength
  have h1 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; simp
  · have h2 : x < 2 ^ (Nat.log 2 p + 6) := by
      rw [pow_add] at h1 ⊢
      have : (2:ℕ) ^ 6 = 2 * 2 ^ 5 := by norm_num
      nlinarith
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h2
    omega

theorem encode_length_le (q : CoordinateQuery) :
    (encodeCoordinateQuery q).length ≤ 128 * (q.n + bitLength q.p) := by
  have hp : 1 ≤ q.p := q.primeCondition.1.one_lt.le
  have hn := q.positive
  have hb : ∀ s : Fin 8, (intCode (q.m s)).length ≤ 2 * (bitLength q.p + 5) + 2 := by
    intro s
    rw [ef_intCode_length]
    have := ef_bitLength_le hp
      ((ef_mem_box q.selected s).trans (ef_coefficientBound_le q.p hp))
    omega
  have hsum : (((List.ofFn q.m).map intCode).flatten).length ≤
      8 * (2 * (bitLength q.p + 5) + 2) := by
    rw [List.length_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
    calc ∑ s : Fin 8, ((List.length ∘ intCode) ∘ q.m) s
        ≤ ∑ _s : Fin 8, (2 * (bitLength q.p + 5) + 2) := Finset.sum_le_sum fun s _ => hb s
      _ = 8 * (2 * (bitLength q.p + 5) + 2) := by simp
  unfold encodeCoordinateQuery
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    ef_bits_length]
  have : 1 ≤ bitLength q.p := by unfold bitLength; omega
  omega

end RamanujanLiftTower136.Tower.LA


namespace RamanujanLiftTower136.Tower.LA
open Turing.MultiTapeTM

theorem ef_encBits (w : List Bool) : encBits w = w := rfl

def ef_trCnt (c : ℕ) (b : Bool) : Transducer Bool (Fin (c + 1)) where
  q₀ := 0
  step i _ := if h : (i : ℕ) < c then (⟨i + 1, by omega⟩, []) else (i, [true])
  final _ := if b then [false] else []
  length_step_le := by
    intro i a
    by_cases h : (i : ℕ) < c <;> simp [h]
  length_final_le := by intro i; cases b <;> simp

theorem ef_trCnt_run (c : ℕ) (b : Bool) (i : Fin (c + 1)) (w : List Bool) :
    (ef_trCnt c b).run i w =
      List.replicate (w.length - (c - i)) true ++ (if b then [false] else []) := by
  induction w generalizing i with
  | nil => simp [ef_trCnt]
  | cons a w ih =>
    rw [Transducer.run_cons]
    by_cases h : (i : ℕ) < c
    · have hs : (ef_trCnt c b).step i a = (⟨i + 1, by omega⟩, []) := by simp [ef_trCnt, h]
      rw [hs, ih]
      simp only [List.nil_append, List.length_cons]
      congr 2
      omega
    · have hs : (ef_trCnt c b).step i a = (i, [true]) := by simp [ef_trCnt, h]
      rw [hs, ih]
      have hci : c - (i : ℕ) = 0 := by omega
      simp [hci, List.replicate_succ]

def ef_cnt (c : ℕ) (w : List Bool) : List Bool := List.replicate (w.length - c) true

theorem ef_trCnt_deg (c : ℕ) (b : Bool) :
    ComputableTidilyInDegree (fun w => ef_cnt c w ++ (if b then [false] else []))
      encBits encBits 1 1 :=
  ComputableTidilyInDegree.of_bounds (t := fun a => 4 * (encBits a).length + 8)
    (s := fun _ => 0) ⟨8, fun a => by simp only [pow_one]; omega⟩ (DegreeBounded.const 0)
    (Transducer.computableTidilyInTimeAndSpace (ef_trCnt c b) (fun w => by
      rw [ef_encBits, ef_encBits, ef_trCnt_run]
      simp [ef_cnt, ef_trCnt]))

theorem ef_cnt_deg (c : ℕ) : ComputableTidilyInDegree (ef_cnt c) encBits encBits 1 1 :=
  (ef_trCnt_deg c false).of_enc_eq (fun w => by simp)

theorem ef_zTake_run (u v : List Bool) : zTake.run () u v = v.take u.length := by
  have s1 : ∀ a, zTake.step () (some a, none) = ((), []) := fun _ => rfl
  have s2 : ∀ b, zTake.step () (none, some b) = ((), []) := fun _ => rfl
  have s3 : ∀ a b, zTake.step () (some a, some b) = ((), [b]) := fun _ _ => rfl
  have f0 : zTake.final () = [] := rfl
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [f0]
    | cons b v ih => simpa [s2] using ih
  | cons a u ih =>
    cases v with
    | nil =>
      have : ∀ u : List Bool, zTake.run () u [] = [] := by
        intro u; induction u with
        | nil => simp [f0]
        | cons a u ih => simpa [s1] using ih
      exact this _
    | cons b v => simp [s3, ih]

theorem ef_zDrop_run (u v : List Bool) : zDrop.run () u v = v.drop u.length := by
  have s1 : ∀ a, zDrop.step () (some a, none) = ((), []) := fun _ => rfl
  have s2 : ∀ b, zDrop.step () (none, some b) = ((), [b]) := fun _ => rfl
  have s3 : ∀ a b, zDrop.step () (some a, some b) = ((), []) := fun _ _ => rfl
  have f0 : zDrop.final () = [] := rfl
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [f0]
    | cons b v ih => simpa [s2] using ih
  | cons a u ih =>
    cases v with
    | nil =>
      have : ∀ u : List Bool, zDrop.run () u [] = [] := by
        intro u; induction u with
        | nil => simp [f0]
        | cons a u ih => simpa [s1] using ih
      exact this _
    | cons b v => simp [s3, ih]

theorem ef_zip_tidy {Q : Type} [Finite Q] (τ : ZipTransducer Q) :
    ComputableTidilyInDegree (fun p : List Bool × List Bool => τ.run τ.q₀ p.1 p.2)
      (encPair encBits encBits) encBits 1 1 := by
  have hp := ZipTransducer.computableInDegree τ (enc₁ := encBits) (enc₂ := encBits)
    (encOut := encBits) (f := fun p : List Bool × List Bool => τ.run τ.q₀ p.1 p.2)
    (fun _ => rfl)
  obtain ⟨t, s, ht, hs, k, Q', hfin, tm, htm⟩ := Internal.NormalForm.degree hp
  exact ⟨⟨t, s, ht, hs, k, Q', hfin, tm, htm⟩, hp.2⟩

theorem ef_withCnt_deg (c : ℕ) :
    ComputableTidilyInDegree (fun w => (ef_cnt c w, w)) encBits (encPair encBits encBits) 1 1 :=
  ((ef_cnt_deg c).prod (ComputableTidilyInDegree.of_eq (f := id) (fun _ => rfl))).mono

theorem ef_take_deg (c : ℕ) :
    ComputableTidilyInDegree (fun w : List Bool => w.take (w.length - c)) encBits encBits 1 1 :=
  (((ef_zip_tidy zTake).comp (ef_withCnt_deg c)).mono).of_enc_eq (fun w => by
    simp [show zTake.q₀ = () from rfl, ef_zTake_run, ef_cnt])

theorem ef_drop_deg (c : ℕ) :
    ComputableTidilyInDegree (fun w : List Bool => w.drop (w.length - c)) encBits encBits 1 1 :=
  (((ef_zip_tidy zDrop).comp (ef_withCnt_deg c)).mono).of_enc_eq (fun w => by
    simp [show zDrop.q₀ = () from rfl, ef_zDrop_run, ef_cnt])

abbrev ef_S (c : ℕ) := {s : List Bool // s.length ≤ c}

instance ef_S_finite (c : ℕ) : Finite (ef_S c) := (List.finite_length_le Bool c).to_subtype

def ef_encS (c : ℕ) : ef_S c ↪ List Bool := (Function.Embedding.subtype _).trans encBits

def ef_last (c : ℕ) (w : List Bool) : ef_S c :=
  ⟨w.drop (w.length - c), by simp only [List.length_drop]; omega⟩

theorem ef_last_deg (c : ℕ) : ComputableTidilyInDegree (ef_last c) encBits (ef_encS c) 1 1 :=
  (ef_drop_deg c).of_enc_eq (fun _ => rfl)

noncomputable def ef_table (p c' : ℕ) (s : List Bool) : List Bool :=
  if h : wval (s.take c') < (labels p).length then
    ((List.ofFn ((labels p).get ⟨_, h⟩)).map intCode).flatten ++ [(s.drop c').headD false]
  else []

noncomputable def ef_g (p : ℕ) (w : List Bool) : List Bool :=
  (ef_cnt (bitLength (labels p).length + 1) w ++ [false]) ++
    (w.take (w.length - (bitLength (labels p).length + 1)) ++
      ef_table p (bitLength (labels p).length)
        (w.drop (w.length - (bitLength (labels p).length + 1))))

theorem ef_g_deg (p : ℕ) : ComputableTidilyInDegree (ef_g p) encBits encBits 1 1 := by
  have h1 := ef_trCnt_deg (bitLength (labels p).length + 1) true
  have h2 := ef_take_deg (bitLength (labels p).length + 1)
  have h3 := (ComputableTidilyInDegree.of_finite (encIn := ef_encS _) (encMid := encBits)
    (fun s : ef_S (bitLength (labels p).length + 1) =>
      ef_table p (bitLength (labels p).length) s.val)).comp
    (ef_last_deg (bitLength (labels p).length + 1))
  have h4 := ComputableTidilyInDegree.append (encOut := encBits)
    (g := fun w : List Bool => w.take (w.length - (bitLength (labels p).length + 1)) ++
      ef_table p (bitLength (labels p).length)
        (w.drop (w.length - (bitLength (labels p).length + 1)))) h2 h3 (fun _ => rfl)
  exact (ComputableTidilyInDegree.append (encOut := encBits) (g := ef_g p) h1 h4
    (fun _ => by simp [ef_g])).mono

theorem eff_bits_length (w x : ℕ) : (bits w x).length = w := by
  simp [bits]

theorem ef_bits_succ (w x : ℕ) : bits (w + 1) x = decide (x % 2 = 1) :: bits w (x / 2) := by
  simp only [bits, List.ofFn_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  have : x / 2 ^ ((i : ℕ) + 1) = x / 2 / 2 ^ (i : ℕ) := by
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  simp only [this]

theorem ef_wval_bits (w x : ℕ) : wval (bits w x) = x % 2 ^ w := by
  induction w generalizing x with
  | zero => simp [bits, wval, Nat.mod_one]
  | succ w ih =>
    rw [ef_bits_succ, wval, ih, pow_succ, mul_comm (2 ^ w) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

noncomputable def ef_q' (p : ℕ) (hp : admissible p) (q : Query p) : CoordinateQuery :=
  ⟨p, hp, q.n, q.positive, q.t, (labels p).get q.j, List.get_mem _ _, q.liftMode⟩

theorem ef_encodeQuery_length (p : ℕ) (q : Query p) :
    (encodeQuery p q).length = q.n + (bitLength (labels p).length + 1) := by
  simp [encodeQuery, eff_bits_length]

theorem ef_g_encode (p : ℕ) (hp : admissible p) (q : Query p) :
    ef_g p (encodeQuery p q) = encodeCoordinateQuery (ef_q' p hp q) := by
  have hl := ef_encodeQuery_length p q
  have hsub : (encodeQuery p q).length - (bitLength (labels p).length + 1) = q.n := by omega
  have htake : (encodeQuery p q).take q.n = bits q.n q.t.val := by
    simp only [encodeQuery, List.append_assoc]
    exact List.take_left' (eff_bits_length _ _)
  have hdrop : (encodeQuery p q).drop q.n =
      bits (bitLength (labels p).length) q.j.val ++ [q.liftMode] := by
    simp only [encodeQuery, List.append_assoc]
    exact List.drop_left' (eff_bits_length _ _)
  have hj : q.j.val < 2 ^ bitLength (labels p).length :=
    q.j.isLt.trans (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hw : wval ((bits (bitLength (labels p).length) q.j.val ++ [q.liftMode]).take
      (bitLength (labels p).length)) = q.j.val := by
    rw [List.take_left' (eff_bits_length _ _), ef_wval_bits, Nat.mod_eq_of_lt hj]
  have htab : ef_table p (bitLength (labels p).length)
      (bits (bitLength (labels p).length) q.j.val ++ [q.liftMode]) =
      ((List.ofFn ((labels p).get q.j)).map intCode).flatten ++ [q.liftMode] := by
    unfold ef_table
    rw [dif_pos (by rw [hw]; exact q.j.isLt)]
    rw [List.drop_left' (eff_bits_length _ _)]
    congr
  unfold ef_g ef_cnt
  rw [hsub, htake, hdrop, htab]
  simp [encodeCoordinateQuery, ef_q']

theorem ef_liftBit_arith (n W : ℕ) (hW : W < 2 ^ (n + 1)) :
    decide (W / 2 ^ n % 2 = 1) = decide ((((W : ℤ) - ((W % 2 ^ n : ℕ) : ℤ)) / (2 ^ n : ℤ)) = 1) := by
  have hpos : 0 < 2 ^ n := by positivity
  have hk : W / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; rw [pow_succ] at hW; linarith
  have hdm := Nat.div_add_mod W (2 ^ n)
  have h1 : ((W : ℤ) - ((W % 2 ^ n : ℕ) : ℤ)) = (2 ^ n : ℤ) * ((W / 2 ^ n : ℕ) : ℤ) := by
    have : (W : ℤ) = ((2 ^ n * (W / 2 ^ n) + W % 2 ^ n : ℕ) : ℤ) := by rw [hdm]
    rw [this]; push_cast; ring
  rw [h1, Int.mul_ediv_cancel_left _ (by positivity)]
  interval_cases h : W / 2 ^ n <;> simp

theorem ef_toZModPow_val (n : ℕ) (a : ℤ_[2]) :
    (PadicInt.toZModPow n a).val = (PadicInt.toZModPow (n + 1) a).val % 2 ^ n := by
  have hc := PadicInt.zmod_cast_comp_toZModPow (p := 2) n (n + 1) (Nat.le_succ n)
  rw [← hc, RingHom.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

theorem ef_coord_eq (p : ℕ) (hp : admissible p) (q : Query p) :
    coordinateAnswer (ef_q' p hp q) = queryAnswer p q := by
  unfold coordinateAnswer queryAnswer liftBit neighbor neighborMatrix generator ef_q'
  cases q.liftMode with
  | false => simp
  | true =>
    simp only [if_true]
    congr 1
    rw [ef_toZModPow_val q.n, ef_liftBit_arith _ _ (ZMod.val_lt _)]

theorem ef_strongly_explicit_all (p : ℕ) (hp : admissible p) : stronglyExplicit p := by
  have hdeg : ComputableTidilyInDegree (laAlgo ∘ ef_g p) encBits encBits 3 1 :=
    (laAlgo_degree.comp (ef_g_deg p)).mono
  obtain ⟨tm, iA, oA, c, hc, hfin, hout, -⟩ := bridge hdeg (by norm_num)
  refine ⟨c * (bitLength (labels p).length + 3) ^ 3, by positivity,
    { tm := tm, inputAlphabet := iA, outputAlphabet := oA,
      time := fun L => c * (L + 1) ^ 3,
      outputsFun := fun q => ?_ }, hfin, fun q => ?_⟩
  · have h := (hout (encodeQuery p q)).some
    rw [Function.comp_apply, ef_g_encode p hp q, laAlgo_spec _ (sDen_odd _), specAnswer_eq,
      ef_coord_eq] at h
    exact h
  · show c * ((encodeQuery p q).length + 1) ^ 3 ≤ _
    rw [ef_encodeQuery_length]
    have hn := q.positive
    have hle : q.n + (bitLength (labels p).length + 1) + 1 ≤
        (bitLength (labels p).length + 3) * q.n := by nlinarith
    calc c * (q.n + (bitLength (labels p).length + 1) + 1) ^ 3
        ≤ c * ((bitLength (labels p).length + 3) * q.n) ^ 3 :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle 3)
      _ = c * (bitLength (labels p).length + 3) ^ 3 * q.n ^ 3 := by ring

end RamanujanLiftTower136.Tower.LA


namespace RamanujanLiftTower136.Tower.LA
open Turing.MultiTapeTM

theorem stackSpace_mono {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)} {B B' : ℕ}
    (h : stackSpace tm l B) (hB : B ≤ B') : stackSpace tm l B' := by
  intro s c hc
  exact (h s c hc).trans hB

theorem len_bound (q : CoordinateQuery) :
    (encodeCoordinateQuery q).length + 1 ≤ 129 * (q.n + bitLength q.p) := by
  have h := encode_length_le q
  have := q.positive
  omega

theorem localAlgorithm_LA : localAlgorithm := by
  obtain ⟨tm, iA, oA, c, hc, hfin, hout, hsp⟩ := bridge laAlgo_degree (by norm_num)
  have hpow : ∀ q : CoordinateQuery, c * ((encodeCoordinateQuery q).length + 1) ^ 3 ≤
      (c * 129 ^ 3) * (q.n + bitLength q.p) ^ 3 := by
    intro q
    have h := Nat.pow_le_pow_left (len_bound q) 3
    calc c * ((encodeCoordinateQuery q).length + 1) ^ 3
        ≤ c * (129 * (q.n + bitLength q.p)) ^ 3 := Nat.mul_le_mul_left c h
      _ = (c * 129 ^ 3) * (q.n + bitLength q.p) ^ 3 := by ring
  refine ⟨c * 129 ^ 3, c * 129 ^ 3, 3, by positivity, by positivity,
    { tm := tm, inputAlphabet := iA, outputAlphabet := oA,
      time := fun L => c * (L + 1) ^ 3,
      outputsFun := fun q => ?_ }, hfin, fun q => hpow q, fun q => ?_, ef_strongly_explicit_all⟩
  · have h := (hout (encodeCoordinateQuery q)).some
    rw [laAlgo_spec q (sDen_odd q), specAnswer_eq] at h
    exact h
  · exact stackSpace_mono (hsp (encodeCoordinateQuery q)) (hpow q)

end RamanujanLiftTower136.Tower.LA

open RamanujanLiftTower136.Tower in
theorem solution : localAlgorithm := LA.localAlgorithm_LA
