-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.G3core_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.959214+00:00
-- url     : https://prove2.me/submissions/aa0d3930-1255-4e42-95b8-38f874dcb692

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold

set_option autoImplicit false

open Turing.MultiTapeTM CookPvsNP

namespace SetCoverThreshold.SetCover.SCT.P_ARITH

abbrev UState := ℕ × Bool × List Bool × List Bool

def ustep (st : UState) (b : Bool) : UState :=
  if st.1 = 0 then
    (if st.2.1 && !b then (0, false, st.2.2.1, st.2.2.2) else (1, st.2.1, st.2.2.1, st.2.2.2))
  else if st.1 = 1 then (2, st.2.1, st.2.2.1, st.2.2.2)
  else if st.2.1 then (0, st.2.1, b :: st.2.2.1, st.2.2.2)
  else (0, st.2.1, st.2.2.1, b :: st.2.2.2)

def unbin (w : List Bool) : List Bool × List Bool :=
  let st := w.foldl ustep (0, true, [], [])
  (st.2.2.1.reverse, st.2.2.2.reverse)

theorem lenU (n : ℕ) : (encUnary n).length = n := by
  show (List.replicate n true).length = n
  simp

theorem lenB (b : Bool) : (encBool b).length = 1 := rfl

theorem lenBits (l : List Bool) : (encBits l).length = l.length := rfl

abbrev encU : UState ↪ List Bool := encPair encUnary (encPair encBool (encPair encBits encBits))

theorem ustep_poly : ComputableInPolyTime (fun p : UState × Bool => ustep p.1 p.2)
    (encPair encU encBool) encU := by
  unfold ustep
  fun_prop

theorem unbin_poly : ComputableInPolyTime unbin encBits (encPair encBits encBits) := by
  have hfold : ComputableInPolyTime (fun w : List Bool => w.foldl ustep (0, true, [], []))
      encBits encU := by
    refine .of_tidy (ComputableTidilyInPolyTime.foldl_of_bounded_growth
      (encA := encBool) (encL := encBits) (growth := 8)
      (ComputableInPolyTime.id').tidy (ComputableInPolyTime.const _).tidy ustep_poly.tidy ?_)
    intro st b
    rcases st with ⟨p, f, sa, ta⟩
    unfold ustep
    split_ifs <;> simp only [length_encPair, lenU, lenB, lenBits, List.length_cons] <;> omega
  unfold unbin
  fun_prop

theorem unbin_spec (s t : List Bool) : unbin (bpair s t) = (s, t) := by
  have hs : ∀ (s sa : List Bool),
      (s.flatMap (fun b => [true, false, b])).foldl ustep (0, true, sa, []) =
        (0, true, s.reverse ++ sa, []) := by
    intro s
    induction s with
    | nil => intro sa; simp
    | cons b s ih => intro sa; simp [ustep, ih]
  have ht : ∀ (t sa ta : List Bool),
      (t.flatMap (fun b => [true, true, b])).foldl ustep (0, false, sa, ta) =
        (0, false, sa, t.reverse ++ ta) := by
    intro t
    induction t with
    | nil => intro sa ta; simp
    | cons b t ih => intro sa ta; simp [ustep, ih]
  unfold unbin bpair
  rw [List.foldl_append, hs, List.foldl_cons]
  simp only [List.append_nil]
  have : ustep (0, true, s.reverse, []) false = (0, false, s.reverse, []) := by simp [ustep]
  rw [this, ht]
  simp

/-- `2 ^ a` in unary, computed as `min (2^a) (p+1)` with `a = log log p`. -/
def pw (C t p : ℕ) : ℕ := (min (2 ^ Nat.log 2 (Nat.log 2 p)) (p + 1)) ^ (2 ^ t * C)

theorem two_pow_loglog_le (p : ℕ) : 2 ^ Nat.log 2 (Nat.log 2 p) ≤ p + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.log 2 p) with h | h
  · rw [h]; simp
  · have h1 : 2 ^ Nat.log 2 (Nat.log 2 p) ≤ Nat.log 2 p := Nat.pow_log_le_self 2 (by omega)
    have h2 : Nat.log 2 p ≤ p := Nat.log_le_self 2 p
    omega

theorem pw_eq (C t p : ℕ) : pw C t p = 2 ^ ell C t p := by
  unfold pw ell
  rw [min_eq_left (two_pow_loglog_le p), ← pow_mul]
  congr 1
  ring

theorem pw_poly (C t : ℕ) : ComputableInPolyTime (pw C t) encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun p : ℕ => Nat.log 2 (Nat.log 2 p)) encUnary encUnary :=
    .of_tidy (ComputableTidilyInPolyTime.unary_log_two.comp ComputableTidilyInPolyTime.unary_log_two)
  have hpow : ComputableInPolyTime (fun p : ℕ => 2 ^ Nat.log 2 (Nat.log 2 p)) encUnary encNat :=
    .of_tidy (ComputableTidilyInPolyTime.binary_two_pow.comp hlog.tidy)
  have hp1 : ComputableInPolyTime (fun p : ℕ => p + 1) encUnary encUnary := by fun_prop
  have hmin : ComputableInPolyTime (fun p : ℕ => min (p + 1) (2 ^ Nat.log 2 (Nat.log 2 p)))
      encUnary encUnary := ComputableInPolyTime.binary_min_unary' hp1 hpow
  have : pw C t = fun p => (min (p + 1) (2 ^ Nat.log 2 (Nat.log 2 p))) ^ (2 ^ t * C) := by
    funext p; unfold pw; rw [min_comm]
  rw [this]
  exact .of_tidy ((ComputableTidilyInPolyTime.unary_pow _).comp hmin.tidy)


def G1f (C t : ℕ) (z : List Bool) : List Bool :=
  encUnary (unbin z).2.length ++ false :: encUnary (pw C t (unbin z).2.length)

theorem G1f_poly (C t : ℕ) : ComputableInPolyTime (G1f C t) encBits encBits := by
  have hp : ComputableTidilyInPolyTime (fun z : List Bool => (unbin z).2.length) encBits encUnary :=
    ComputableTidilyInPolyTime.length_bits.comp
      ((ComputableTidilyInPolyTime.snd encBits encBits).comp unbin_poly.tidy)
  have hU : ComputableTidilyInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
    ComputableTidilyInPolyTime.of_eq fun _ => rfl
  have h1 := hU.comp hp
  have h2 := hU.comp ((pw_poly C t).tidy.comp hp)
  have h3 : ComputableTidilyInPolyTime (fun z : List Bool => false :: encUnary (pw C t (unbin z).2.length))
      encBits encBits := ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const false) h2
  exact .of_tidy (ComputableTidilyInPolyTime.bitsAppend h1 h3)

def hOf (C t p : ℕ) : ℕ := (2 ^ t * C) * Nat.log 2 (Nat.log 2 p) / 2

theorem hOf_eq (C t p : ℕ) : hOf C t p = ell C t p / 2 := by
  unfold hOf ell; rw [mul_assoc]

def G3f (C t k Num D : ℕ) (x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ) : List Bool :=
  [decide (D * x.2.2.2 < k * ((3 * x.1.length / 5) ^ hOf C t x.2.1 * x.1.length ^ hOf C t x.2.1) *
    Num * Nat.log 2 x.2.2.1.length)]

theorem G3f_poly (C t k Num D : ℕ) : ComputableInPolyTime (G3f C t k Num D)
    (encPair (encList (encList (encPair encBool encUnary))) (encPair encUnary (encPair (encList (encList encUnary)) encUnary)))
    encBits := by
  let E := encPair (encList (encList (encPair encBool encUnary))) (encPair encUnary (encPair (encList (encList encUnary)) encUnary))
  have hcl : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.1) E
      (encList (encList (encPair encBool encUnary))) := ComputableTidilyInPolyTime.fst _ _
  have hrest : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.2) E
      (encPair encUnary (encPair (encList (encList encUnary)) encUnary)) := ComputableTidilyInPolyTime.snd _ _
  have hp : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.2.1) E
      encUnary := (ComputableTidilyInPolyTime.fst _ _).comp hrest
  have hr2 : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.2.2) E
      (encPair (encList (encList encUnary)) encUnary) := (ComputableTidilyInPolyTime.snd _ _).comp hrest
  have hT : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.2.2.1) E
      (encList (encList encUnary)) := (ComputableTidilyInPolyTime.fst _ _).comp hr2
  have hv : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.2.2.2) E
      encUnary := (ComputableTidilyInPolyTime.snd _ _).comp hr2
  have hB : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.1.length) E
      encUnary := (ComputableTidilyInPolyTime.length_list _).comp hcl
  have hTl : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ => x.2.2.1.length) E
      encUnary := (ComputableTidilyInPolyTime.length_list _).comp hT
  have toB := ComputableTidilyInPolyTime.unary_to_binary
  have hBb := toB.comp hB
  have hAb : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ =>
      3 * x.1.length / 5) E encNat :=
    ComputableTidilyInPolyTime.binary_div.comp
      ((ComputableTidilyInPolyTime.binary_mul.comp ((ComputableTidilyInPolyTime.const 3).prod hBb)).prod
        (ComputableTidilyInPolyTime.const 5))
  have hh : ComputableTidilyInPolyTime (fun x : List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ =>
      hOf C t x.2.1) E encUnary := by
    have hl := ComputableTidilyInPolyTime.unary_log_two.comp
      (ComputableTidilyInPolyTime.unary_log_two.comp hp)
    have hm := ComputableTidilyInPolyTime.unary_mul.comp ((ComputableTidilyInPolyTime.const (2 ^ t * C)).prod hl)
    exact (ComputableTidilyInPolyTime.unary_div_const 2).comp hm
  have hApow := ComputableTidilyInPolyTime.binary_pow.comp (hAb.prod hh)
  have hBpow := ComputableTidilyInPolyTime.binary_pow.comp (hBb.prod hh)
  have hQ := ComputableTidilyInPolyTime.binary_mul.comp (hApow.prod hBpow)
  have hkQ := ComputableTidilyInPolyTime.binary_mul.comp ((ComputableTidilyInPolyTime.const k).prod hQ)
  have hkQN := ComputableTidilyInPolyTime.binary_mul.comp (hkQ.prod (ComputableTidilyInPolyTime.const Num))
  have hlog := toB.comp (ComputableTidilyInPolyTime.unary_log_two.comp hTl)
  have hR := ComputableTidilyInPolyTime.binary_mul.comp (hkQN.prod hlog)
  have hL := ComputableTidilyInPolyTime.binary_mul.comp ((ComputableTidilyInPolyTime.const D).prod (toB.comp hv))
  have hlt := ComputableTidilyInPolyTime.binary_lt.comp (hL.prod hR)
  have hout : ComputableTidilyInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableTidilyInPolyTime.of_eq fun _ => rfl
  exact .of_tidy (hout.comp hlt)

end SetCoverThreshold.SetCover.SCT.P_ARITH

open SetCoverThreshold.SetCover.SCT.P_ARITH in
theorem SetCoverThreshold.SetCover.SCT.G1_exists_pf (C t : ℕ) : ∃ G1 : List Bool → List Bool, ComputableInPolyTime G1 encBits encBits ∧
    ∀ (y : List Bool) (p : ℕ), G1 (bpair y (List.replicate p true)) = unaryPair p (2 ^ ell C t p) := by
  refine ⟨G1f C t, G1f_poly C t, fun y p => ?_⟩
  unfold G1f
  rw [unbin_spec, List.length_replicate, pw_eq]
  rfl

open SetCoverThreshold.SetCover.SCT.P_ARITH in
theorem SetCoverThreshold.SetCover.SCT.G3core_exists_pf (C t k Num D : ℕ) :
    ∃ G : (List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ) → List Bool,
      ComputableInPolyTime G (encPair (encList (encList (encPair encBool encUnary)))
        (encPair encUnary (encPair (encList (encList encUnary)) encUnary))) encBits ∧
      ∀ cl p T v, G (cl, p, T, v) =
        [decide (D * v < k * ((3 * cl.length / 5) ^ (ell C t p / 2) * cl.length ^ (ell C t p / 2)) *
          Num * Nat.log 2 T.length)] := by
  refine ⟨G3f C t k Num D, G3f_poly C t k Num D, fun cl p T v => ?_⟩
  unfold G3f
  rw [hOf_eq]


open CookPvsNP Turing.MultiTapeTM SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution (C t k Num D : ℕ) :
    ∃ G : (List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ) → List Bool,
      ComputableInPolyTime G (encPair (encList (encList (encPair encBool encUnary))) (encPair encUnary (encPair (encList (encList encUnary)) encUnary))) encBits ∧
      ∀ cl p T v, G (cl, p, T, v) =
        [decide (D * v < k * ((3 * cl.length / 5) ^ (ell C t p / 2) * cl.length ^ (ell C t p / 2)) *
          Num * Nat.log 2 T.length)] := by
  apply SetCoverThreshold.SetCover.SCT.G3core_exists_pf <;> assumption
