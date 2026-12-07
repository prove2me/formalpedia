-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.regularParameters_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:41.233171+00:00
-- url     : https://prove2.me/submissions/7e20acaa-87ac-49f5-9354-c8bc05cf05f6

import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular
import Definitions.hex_f5.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExchange
import Theorems.hex_70.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_mem_regular_on_both
import Theorems.hex_24.hex_c9.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_regular_tail

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.regularParameters_exchange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.insertSecond from Definitions.hex_f5.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExchange

open Relation RingTheory.Sequence Submodule IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK
open private insertSecond from Definitions.hex_f5.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExchange

universe u

variable {R : Type u} [CommRing R]

private lemma cons_step {M : Type u} [AddCommGroup M] [Module R M]
    {x : R} (hx : IsSMulRegular M x) {a b : List R}
    (h : RegularParameterStep (QuotSMulTop x M) a b) :
    RegularParameterStep M (x :: a) (x :: b) := by
  cases h with
  | replace pre post r s hr hs =>
    exact .replace (x :: pre) post r s (IsRegular.cons hx hr) (IsRegular.cons hx hs)

private lemma mem_maximal_of_regular {M : Type u} [AddCommGroup M] [Module R M]
    [IsLocalRing R] {as : List R} (h : IsRegular M as) {y : R} (hy : y ∈ as) :
    y ∈ maximalIdeal R := by
  apply IsLocalRing.le_maximalIdeal (J := Ideal.ofList as) _ (Ideal.subset_span hy)
  intro htop
  exact h.top_ne_smul (by rw [htop, top_smul])

private lemma regular_insertSecond {M : Type u} [AddCommGroup M] [Module R M]
    [IsLocalRing R] [IsNoetherian R M]
    {x : R} (hx : IsSMulRegular M x) {a : List R}
    (h : IsRegular (QuotSMulTop x M) a) : IsRegular M (insertSecond x a) := by
  cases a with
  | nil => exact IsRegular.cons hx h
  | cons y ys => exact IsLocalRing.isRegular_of_perm (IsRegular.cons hx h) (.swap y x ys)

private lemma insertSecond_step {M : Type u} [AddCommGroup M] [Module R M]
    [IsLocalRing R] [IsNoetherian R M]
    {x : R} (hx : IsSMulRegular M x) {a b : List R}
    (h : RegularParameterStep (QuotSMulTop x M) a b) :
    RegularParameterStep M (insertSecond x a) (insertSecond x b) := by
  cases h with
  | replace pre post r s hr hs =>
    cases pre with
    | nil =>
      exact .replace [] (x :: post) r s (regular_insertSecond hx hr) (regular_insertSecond hx hs)
    | cons c cs =>
      exact .replace (c :: x :: cs) post r s (regular_insertSecond hx hr) (regular_insertSecond hx hs)

/-- Two regular sequences of the same length are related by elementary exchanges -/
theorem _root_.solution [IsNoetherianRing R] [IsLocalRing R] (n : ℕ)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {a b : List R} (ha : IsRegular M a) (hb : IsRegular M b)
    (hla : a.length = n) (hlb : b.length = n) :
    ReflTransGen (RegularParameterStep M) a b := by
  induction n generalizing M a b with
  | zero =>
    rw [List.length_eq_zero_iff.mp hla, List.length_eq_zero_iff.mp hlb]
  | succ n ih =>
    cases a with
    | nil => simp at hla
    | cons a as =>
      cases b with
      | nil => simp at hlb
      | cons b bs =>
        have hla' : as.length = n := by simpa using hla
        have hlb' : bs.length = n := by simpa using hlb
        cases n with
        | zero =>
          simp only [List.length_eq_zero_iff] at hla' hlb'
          subst as
          subst bs
          exact .single (.replace [] [] a b ha hb)
        | succ n =>
          have ⟨hra, has⟩ := (isRegular_cons_iff M a as).mp ha
          have ⟨hrb, hbs⟩ := (isRegular_cons_iff M b bs).mp hb
          have hma (y : R) (hy : y ∈ as) := mem_maximal_of_regular ha (List.mem_cons_of_mem a hy)
          have hmb (y : R) (hy : y ∈ bs) := mem_maximal_of_regular hb (List.mem_cons_of_mem b hy)
          have hw (xs : List R) {L : Type u} [AddCommGroup L] [Module R L]
              (hl : xs.length = n + 1) (hxs : IsRegular L xs)
              (hm : ∀ y ∈ xs, y ∈ maximalIdeal R) :
              ∃ y ∈ maximalIdeal R, IsSMulRegular L y := by
            cases xs with
            | nil => simp at hl
            | cons y ys => exact ⟨y, hm y List.mem_cons_self, ((isRegular_cons_iff _ _ _).mp hxs).1⟩
          obtain ⟨x, hx, hxA, hxB⟩ :=
            exists_mem_regular_on_both (maximalIdeal R) (hw as hla' has hma) (hw bs hlb' hbs hmb)
          obtain ⟨as', hla'', _, has'⟩ :=
            exists_regular_tail x hx hxA as hma has n (by omega)
          obtain ⟨bs', hlb'', _, hbs'⟩ :=
            exists_regular_tail x hx hxB bs hmb hbs n (by omega)
          have hax := IsRegular.cons hra (IsRegular.cons hxA has')
          have hbx := IsRegular.cons hrb (IsRegular.cons hxB hbs')
          have hax' := IsLocalRing.isRegular_of_perm hax (.swap x a as')
          have hbx' := IsLocalRing.isRegular_of_perm hbx (.swap x b bs')
          have ⟨hrx, hasx⟩ := (isRegular_cons_iff M x (a :: as')).mp hax'
          have ⟨_, hbsx⟩ := (isRegular_cons_iff M x (b :: bs')).mp hbx'
          have hleft := ih has (IsRegular.cons hxA has') hla' (by simp [hla''])
          have hmid := ih hasx hbsx (by simp [hla'']) (by simp [hlb''])
          have hright := ih (IsRegular.cons hxB hbs') hbs (by simp [hlb'']) hlb'
          exact (ReflTransGen.lift (a :: ·) (fun _ _ ↦ cons_step hra) _ _ hleft).trans
            ((ReflTransGen.lift (insertSecond x) (fun _ _ ↦ insertSecond_step hrx) _ _ hmid).trans
              (ReflTransGen.lift (b :: ·) (fun _ _ ↦ cons_step hrb) _ _ hright))

end WeilConjectures.PoincareDuality.TraceFK

end
