-- Prove2me | solution 1 for P06Chain.degree_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:47:49.538056+00:00
-- url     : https://prove2.me/submissions/da2a415a-6b4f-4163-98ca-b228addcb74b

import Definitions.hex_8e.hex_b3.Def_P06Chain
import Theorems.hex_3b.hex_ba.Thm_DirectedPathIPSSourceDegree_exact_degree_and_size
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace ChainTransport
open MvPolynomial DirectedPathIPSSourceDegree

private def encode {n : ℕ} : Var n → P06Chain.Vars n
  | .input i => .inl i
  | .source => .inr (.inl ⟨0, by omega⟩)
  | .edge i => .inr (.inl ⟨i.val + 1, by have := i.isLt; omega⟩)
  | .sink => .inr (.inl ⟨n, by omega⟩)
  | .booleanAxiom i => .inr (.inr i)

private def decode {n : ℕ} : P06Chain.Vars n → Var n
  | .inl i => .input i
  | .inr (.inr i) => .booleanAxiom i
  | .inr (.inl j) => if h : j.val = 0 then .source else
      if h' : j.val = n then .sink else .edge ⟨j.val - 1, by have := j.isLt; omega⟩

private def letters {n : ℕ} (hn : 0 < n) : Var n ≃ P06Chain.Vars n where
  toFun := encode
  invFun := decode
  left_inv v := by
    cases v with
    | input i => rfl
    | booleanAxiom i => rfl
    | source => simp [encode, decode]
    | sink => simp [encode, decode, Nat.ne_of_gt hn]
    | edge i =>
      have h : i.val + 1 < n := by have := i.isLt; omega
      simp [encode, decode, h.ne]
  right_inv v := by
    rcases v with i | (j | i)
    · rfl
    · by_cases h0 : j.val = 0
      · simp [decode, encode, h0, Fin.ext_iff]
      · by_cases hl : j.val = n
        · simp [decode, encode, hl, hn.ne', Fin.ext_iff]
        · have back : j.val - 1 + 1 = j.val := by omega
          simp [decode, encode, h0, hl, back]
    · rfl

private abbrev transport {n : ℕ} (hn : 0 < n) := renameEquiv (ZMod 2) (letters hn)

private theorem degree {n : ℕ} (hn : 0 < n) (p : Poly (ZMod 2) n) :
    ((transport hn) p).totalDegree = p.totalDegree := totalDegree_renameEquiv _ _

private def zeroAt {n : ℕ} : P06Chain.Vars n → P06Chain.Poly n
  | .inl i => P06Chain.xVar i
  | .inr (.inl _) => 0
  | .inr (.inr _) => 0

private def generators {n : ℕ} (hn : 0 < n) : P06Chain.Vars n → P06Chain.Poly n
  | .inl i => P06Chain.xVar i
  | .inr (.inl i) => P06Chain.chainF hn i
  | .inr (.inr i) => P06Chain.chainB i

private theorem zero_letter {n : ℕ} (hn : 0 < n) (v : Var n) :
    transport hn (zeroPlaceholderSubstitution v) = zeroAt (letters hn v) := by
  cases v <;> simp [transport, letters, encode, zeroPlaceholderSubstitution, zeroAt,
    inputX, P06Chain.xVar]

private theorem equation_letter {n : ℕ} (hn : 0 < n) (v : Var n) :
    transport hn (inputSubstitution hn v) = generators hn (letters hn v) := by
  cases v with
  | input i => simp [transport, letters, encode, inputSubstitution, generators, inputX, P06Chain.xVar]
  | booleanAxiom i => simp [transport, letters, encode, inputSubstitution, booleanConstraint,
      generators, P06Chain.chainB, inputX, P06Chain.xVar]
  | source => simp [transport, letters, encode, inputSubstitution, sourceConstraint, generators,
      P06Chain.chainF, P06Chain.xAt, inputX, P06Chain.xVar]
  | sink =>
    have lt : n - 1 < n := by omega
    simp [transport, letters, encode, inputSubstitution, sinkConstraint, generators,
      P06Chain.chainF, P06Chain.xAt, hn.ne', Nat.mod_eq_of_lt lt, inputX, P06Chain.xVar]
  | edge i =>
    have h : i.val + 1 < n := by have := i.isLt; omega
    have h' : i.val < n := by omega
    simp [transport, letters, encode, inputSubstitution, edgeConstraint, generators,
      P06Chain.chainF, P06Chain.xAt, h.ne, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h',
      inputX, P06Chain.xVar]

private theorem commute {n : ℕ} (hn : 0 < n) (f : Var n → Poly (ZMod 2) n)
    (g : P06Chain.Vars n → P06Chain.Poly n)
    (agree : ∀ v, transport hn (f v) = g (letters hn v)) (p : Poly (ZMod 2) n) :
    transport hn (eval₂ C f p) = eval₂ C g (transport hn p) := by
  have h : (rename (letters hn)).comp (aeval f) = (aeval g).comp (rename (letters hn)) := by
    apply algHom_ext
    intro v
    simpa only [AlgHom.comp_apply, aeval_X, rename_X, transport, renameEquiv_apply] using agree v
  exact DFunLike.congr_fun h p

private theorem legal {n : ℕ} (hn : 0 < n) (p : Poly (ZMod 2) n) :
    P06Chain.IsCertificate hn (transport hn p) ↔ IsRefutation hn p := by
  have z := commute hn zeroPlaceholderSubstitution zeroAt (zero_letter hn) p
  have f := commute hn (inputSubstitution hn) (generators hn) (equation_letter hn) p
  change (eval₂ C zeroAt (transport hn p) = 0 ∧ eval₂ C (generators hn) (transport hn p) = 1) ↔ _
  rw [← z, ← f, IsRefutation]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(transport hn).injective (a.trans (transport hn).map_zero.symm),
      (transport hn).injective (b.trans (transport hn).map_one.symm)⟩
  · rintro ⟨a,b⟩
    simp only [a, b, map_zero, map_one, and_self]

end ChainTransport

open P06Chain ChainTransport

theorem solution :
    ∀ (n : Nat) (hn : 0 < n) (C : Poly n),
      IsCertificate hn C → proposedDegree n ≤ C.totalDegree := by
  intro n hn C hC
  obtain ⟨p, rfl⟩ := (transport hn).surjective C
  have lo := (DirectedPathIPSSourceDegree.exact_degree_and_size.{0,0}.1 (ZMod 2) n hn).2 p ((legal hn p).mp hC)
  simpa only [degree, proposedDegree, Nat.log2_eq_log_two, DirectedPathIPSSourceDegree.targetDegree] using lo
