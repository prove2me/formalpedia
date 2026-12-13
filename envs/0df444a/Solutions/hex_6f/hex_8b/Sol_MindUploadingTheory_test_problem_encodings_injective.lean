-- Prove2me | solution 1 for MindUploadingTheory.test_problem_encodings_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:04:53.307502+00:00
-- url     : https://prove2.me/submissions/5c69a376-7f41-4bcf-ab13-c4bccc296fb3

import Definitions.hex_05.hex_5d.Def_MUT_FiniteTestProblems
import Definitions.hex_ad.hex_c8.Def_MUT_SuccinctTestProblems
import Mathlib.Data.List.TakeDrop

open MindUploadingTheory
set_option maxHeartbeats 800000

private def p2mPF {A B : Type} (c : A → List B) : Prop :=
  ∀ {a b : A} {u v : List B}, c a ++ u = c b ++ v → a = b ∧ u = v

private theorem p2m_split {B : Type} {a b u v : List B}
    (hLen : a.length = b.length) (h : a ++ u = b ++ v) : a = b ∧ u = v := by
  have hp : a = b := by
    have h' := congrArg (List.take a.length) h
    simpa [hLen] using h'
  exact ⟨hp, List.append_cancel_left (hp ▸ h)⟩

private theorem p2m_unary {n m : ℕ} {u v : List Bool}
    (h : List.replicate n true ++ false :: u =
         List.replicate m true ++ false :: v) : n = m ∧ u = v := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      obtain ⟨hn, hv⟩ := ih (by simpa only [List.replicate_succ, List.cons_append,
        List.cons.injEq, true_and] using h)
      exact ⟨congrArg Nat.succ hn, hv⟩

private theorem p2m_nat : p2mPF testNatCode := by
  intro a b u v h
  simp only [testNatCode, List.append_assoc, List.singleton_append] at h
  obtain ⟨hl, ht⟩ := p2m_unary h
  obtain ⟨he, huv⟩ := p2m_split hl ht
  exact ⟨by simpa using congrArg Computability.decodeNat he, huv⟩

private theorem p2m_boolList : p2mPF testBoolListCode := by
  intro a b u v h
  simp only [testBoolListCode, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := p2m_nat h
  exact p2m_split hl ht

private theorem p2m_rat : p2mPF testRatCode := by
  intro q r u v h
  simp only [testRatCode, List.append_assoc, List.singleton_append] at h
  obtain ⟨hs, hh⟩ := List.cons.inj h
  obtain ⟨ha, ht⟩ := p2m_nat (a := q.num.natAbs) (b := r.num.natAbs) hh
  obtain ⟨hd, hu⟩ := p2m_nat (a := q.den) (b := r.den) ht
  refine ⟨Rat.ext ?_ hd, hu⟩
  by_cases hq : q.num < 0 <;> by_cases hr : r.num < 0 <;>
    simp [hq, hr] at hs <;> omega

private theorem p2m_many {A B : Type} {c : A → List B} (hc : p2mPF c)
    {a b : List A} {u v : List B} (hl : a.length = b.length)
    (h : a.flatMap c ++ u = b.flatMap c ++ v) : a = b ∧ u = v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons x xs => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, hh⟩ := hc (a := x) (b := y) h
      obtain ⟨rfl, rfl⟩ := ih (by simpa using hl) hh
      exact ⟨rfl, rfl⟩

private theorem p2m_natList : p2mPF testNatListCode := by
  intro a b u v h
  simp only [testNatListCode, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := p2m_nat h
  exact p2m_many p2m_nat hl ht

private theorem p2m_ratList : p2mPF testRatListCode := by
  intro a b u v h
  simp only [testRatListCode, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := p2m_nat h
  exact p2m_many p2m_rat hl ht

private theorem p2m_circuit : p2mPF TestBooleanCircuit.code := by
  intro c d u v h
  induction c generalizing d u v with
  | input i =>
    cases d <;> simp [TestBooleanCircuit.code] at h
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · cases ‹Bool› <;> simp [TestBooleanCircuit.code] at h
  | constant b =>
    cases b <;> cases d <;> simp [TestBooleanCircuit.code] at h
    all_goals
      rename_i b'
      cases b' <;> simp [TestBooleanCircuit.code] at h
      all_goals exact ⟨rfl, h⟩
  | neg c ih =>
    cases d <;> simp [TestBooleanCircuit.code, List.append_assoc] at h
    · cases ‹Bool› <;> simp [TestBooleanCircuit.code] at h
    · obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩
  | conj c e ihc ihe =>
    cases d <;> simp [TestBooleanCircuit.code, List.append_assoc] at h
    · cases ‹Bool› <;> simp [TestBooleanCircuit.code] at h
    · obtain ⟨rfl, hh⟩ := ihc h
      obtain ⟨rfl, rfl⟩ := ihe hh
      exact ⟨rfl, rfl⟩
  | disj c e ihc ihe =>
    cases d <;> simp [TestBooleanCircuit.code, List.append_assoc] at h
    · cases ‹Bool› <;> simp [TestBooleanCircuit.code] at h
    · obtain ⟨rfl, hh⟩ := ihc h
      obtain ⟨rfl, rfl⟩ := ihe hh
      exact ⟨rfl, rfl⟩

private theorem p2m_cpacket : p2mPF (fun c : TestBooleanCircuit => testNatListCode c.code) := by
  intro c d u v h
  obtain ⟨hc, ht⟩ := p2m_natList h
  have hEq : c.code ++ [] = d.code ++ [] := by simpa using hc
  exact ⟨(p2m_circuit hEq).1, ht⟩

private theorem p2m_finite : p2mPF finiteTestCode := by
  rintro ⟨ns, na, no, i, o, a, t, n, q⟩ ⟨ns', na', no', i', o', a', t', n', q'⟩ u v h
  simp only [finiteTestCode, List.append_assoc, List.singleton_append] at h
  obtain ⟨hhead, h1⟩ := p2m_natList (a := [ns, na, no, i]) (b := [ns', na', no', i']) h
  simp only [List.cons.injEq, and_true] at hhead
  rcases hhead with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, h2⟩ := p2m_natList (a := o) (b := o') h1
  obtain ⟨rfl, h3⟩ := p2m_boolList (a := a) (b := a') h2
  obtain ⟨rfl, h4⟩ := p2m_ratList (a := t) (b := t') h3
  obtain ⟨rfl, h5⟩ := p2m_unary h4
  obtain ⟨rfl, rfl⟩ := p2m_rat (a := q) (b := q') h5
  exact ⟨rfl, rfl⟩

private theorem p2m_controller : p2mPF controllerTestCode := by
  rintro ⟨d, m, i, a, t⟩ ⟨d', m', i', a', t'⟩ u v h
  simp only [controllerTestCode, List.append_assoc] at h
  obtain ⟨hd, h1⟩ := p2m_boolList (a := finiteTestCode d) (b := finiteTestCode d') h
  have hd' : finiteTestCode d ++ [] = finiteTestCode d' ++ [] := by simpa only [List.append_nil] using hd
  obtain rfl := (p2m_finite (a := d) (b := d') (u := []) (v := []) hd').1
  obtain ⟨hm, h2⟩ := p2m_natList (a := [m,i]) (b := [m',i']) h1
  simp only [List.cons.injEq, and_true] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, h3⟩ := p2m_natList (a := a) (b := a') h2
  obtain ⟨rfl, rfl⟩ := p2m_natList (a := t) (b := t') h3
  exact ⟨rfl, rfl⟩

private theorem p2m_succinct : p2mPF succinctTestCode := by
  rintro ⟨w, init, nxt, a, n⟩ ⟨w', init', nxt', a', n'⟩ u v h
  simp only [succinctTestCode, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := p2m_nat (a := w) (b := w') h
  obtain ⟨rfl, h2⟩ := p2m_boolList (a := init) (b := init') h1
  obtain ⟨hl, h3⟩ := p2m_nat (a := nxt.length) (b := nxt'.length) h2
  obtain ⟨rfl, h4⟩ := p2m_many p2m_cpacket hl h3
  obtain ⟨rfl, h5⟩ := p2m_cpacket (a := a) (b := a') h4
  obtain ⟨rfl, rfl⟩ := p2m_nat (a := n) (b := n') h5
  exact ⟨rfl, rfl⟩

private theorem p2m_inj {A B : Type} {c : A → List B} (hc : p2mPF c) :
    Function.Injective c := fun _ _ h => (hc (u := []) (v := []) (by simpa using h)).1

theorem solution : Function.Injective finiteTestCode ∧
    Function.Injective controllerTestCode ∧ Function.Injective succinctTestCode :=
  ⟨p2m_inj p2m_finite, p2m_inj p2m_controller, p2m_inj p2m_succinct⟩
