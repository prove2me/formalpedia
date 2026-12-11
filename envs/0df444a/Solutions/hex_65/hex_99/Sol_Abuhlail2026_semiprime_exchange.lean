-- Prove2me | solution 1 for Abuhlail2026.semiprime_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:18:03.762958+00:00
-- url     : https://prove2.me/submissions/8c434623-c413-42e5-bf5d-9dcd924c5893

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane164Abu

open Abuhlail2026
open Abuhlail2026.Demiring

variable {S : Type*} (R : Demiring S)

/-- If `s ∈ subClosure A` (witness `a, a' ∈ A`, `s + a = a'`) and `t ∈ S`, then
`mul s t + mul a t = mul a' t` by distributivity. -/
theorem mul_subClosure_add {s a a' t : S}
    (h : R.add s a = a') : R.add (R.mul s t) (R.mul a t) = R.mul a' t := by
  rw [← R.right_distrib, h]

theorem mul_subClosure_add' {s a a' t : S}
    (h : R.add s a = a') : R.add (R.mul t s) (R.mul t a) = R.mul t a' := by
  rw [← R.left_distrib, h]

/-- Key: if `I` is an ideal with `prod I I ⊆ P` and `P` is a k-ideal
(subtractive), then `prod (subClosure I) (subClosure I) ⊆ P`.
Proof: generators `s*t` with `s + a = a'`, `t + b = b'`, `a,a',b,b' ∈ I`.
Expand `(s*t) + (a*t) + (s*b) + (a*b) = a'*b'`? Carefully:
`(s*t)+(a*t) = a'*t`, and `(a'*t)+(a'*b) = a'*b'`.
Products between elements of `I` lie in `P` (since `prod I I ⊆ P`), and here
`a*b`, etc. lie in `I` (ideal) so their products with anything stay in `I`,
hence in `prod I I ⊆ P`. Then subtractivity of `P` strips the added pieces:
from `x + y = z` with `y, z ∈ P` get `x ∈ P` since `P` subtractive. -/
theorem subClosure_prod_subset {I P : Set S} (hI : R.IsIdeal I) (hP : R.IsKIdeal P)
    (hprod : R.prod I I ⊆ P) :
    ∀ {s t : S}, s ∈ R.subClosure I → t ∈ R.subClosure I → R.mul s t ∈ P := by
  obtain ⟨hPid, hPsub⟩ := hP
  obtain ⟨-, hPadd, hPmul⟩ := hPid
  obtain ⟨-, hIadd, hImul⟩ := hI
  have hsub : ∀ {x y z : S}, R.add x y = z → y ∈ P → z ∈ P → x ∈ P := by
    intro x y z hxy hy hz
    exact hPsub.2 ⟨y, hy, z, hz, hxy⟩
  have hprodI : ∀ {u v : S}, u ∈ I → v ∈ I → R.mul u v ∈ P :=
    fun hu hv => hprod (InProd.mul hu hv)
  intro s t hs ht
  obtain ⟨a, haI, a', ha'I, hsa⟩ := hs
  obtain ⟨b, hbI, b', hb'I, htb⟩ := ht
  -- a' * b' ∈ P
  have hab' : R.mul a' b' ∈ P := hprodI ha'I hb'I
  -- (s*t) + (a*t) = a'*t ; (a'*t) + (a'*b) = a'*b'
  have e1 : R.add (R.mul s t) (R.mul a t) = R.mul a' t := mul_subClosure_add R hsa
  have e2 : R.add (R.mul a' t) (R.mul a' b) = R.mul a' b' := by
    rw [← R.left_distrib, htb]
  -- a'*b ∈ P (both in I) hence a'*t ∈ P by subtractivity applied to e2
  have ha'b : R.mul a' b ∈ P := hprodI ha'I hbI
  have ha't : R.mul a' t ∈ P := hsub e2 ha'b hab'
  -- a*t : a ∈ I, t ∈ subClosure I; need a*t ∈ P: similarly expand t:
  -- (a*t) + (a*b) = a*b' ∈ P and a*b ∈ P. But ha't already gives via e1 if a*t ∈ P.
  have hab : R.mul a b ∈ P := hprodI haI hbI
  have hab2 : R.mul a b' ∈ P := hprodI haI hb'I
  have eat : R.add (R.mul a t) (R.mul a b) = R.mul a b' := by
    rw [← R.left_distrib, htb]
  have hat : R.mul a t ∈ P := hsub eat hab hab2
  exact hsub e1 hat ha't

/-- `subClosure I` is an ideal when `I` is an ideal. -/
theorem subClosure_isIdeal {I : Set S} (hI : R.IsIdeal I) :
    R.IsIdeal (R.subClosure I) := by
  obtain ⟨hne, hadd, hmul⟩ := hI
  obtain ⟨a₀, ha₀⟩ := hne
  refine ⟨⟨a₀, a₀, ha₀, R.add a₀ a₀, hadd a₀ ha₀ a₀ ha₀, rfl⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁⟩ := hx
    obtain ⟨b₁, hb₁, b₂, hb₂, h₂⟩ := hy
    refine ⟨R.add a₁ b₁, hadd a₁ ha₁ b₁ hb₁, R.add a₂ b₂, hadd a₂ ha₂ b₂ hb₂, ?_⟩
    -- (x+y) + (a₁+b₁) = (x+a₁) + (y+b₁) = a₂ + b₂
    calc R.add (R.add x y) (R.add a₁ b₁)
        = R.add (R.add x a₁) (R.add y b₁) := by
          have e : R.add (R.add x y) (R.add a₁ b₁) = R.add x (R.add y (R.add a₁ b₁)) :=
            R.add_assoc x y (R.add a₁ b₁)
          rw [e, ← R.add_assoc y a₁ b₁, R.add_comm y a₁, R.add_assoc a₁ y b₁,
            ← R.add_assoc x a₁ (R.add y b₁)]
      _ = R.add a₂ b₂ := by rw [h₁, h₂]
  · intro s x hx
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁⟩ := hx
    constructor
    · -- mul s x ∈ subClosure: (s*x) + (s*a₁) = s*a₂, both in I
      refine ⟨R.mul s a₁, (hmul s a₁ ha₁).1, R.mul s a₂, (hmul s a₂ ha₂).1, ?_⟩
      rw [← R.left_distrib, h₁]
    · refine ⟨R.mul a₁ s, (hmul s a₁ ha₁).2, R.mul a₂ s, (hmul s a₂ ha₂).2, ?_⟩
      rw [← R.right_distrib, h₁]

/-- `subClosure I` is a k-ideal when `I` is an ideal: it is subtractive by
construction (`subClosure (subClosure I) ⊆ subClosure I`). -/
theorem subClosure_isKIdeal {I : Set S} (hI : R.IsIdeal I) :
    R.IsKIdeal (R.subClosure I) := by
  refine ⟨subClosure_isIdeal R hI, ⟨?_, ?_⟩⟩
  · -- nonempty: contains I? a₀ + a₀ ∈ I gives a₀ ∈ subClosure... use same witness
    obtain ⟨hne, hadd, -⟩ := hI
    obtain ⟨a₀, ha₀⟩ := hne
    exact ⟨a₀, a₀, ha₀, R.add a₀ a₀, hadd a₀ ha₀ a₀ ha₀, rfl⟩
  · -- subClosure (subClosure I) ⊆ subClosure I
    intro s hs
    obtain ⟨a, ha, a', ha', hsa⟩ := hs
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁⟩ := ha
    obtain ⟨b₁, hb₁, b₂, hb₂, h₂⟩ := ha'
    -- s + a = a'; a + a₁ = a₂; a' + b₁ = b₂.
    -- s + (a + b₁) = ... need element of I: a₂ + b₂ ∈ I (add-closure), and
    -- s + (a₂ + b₁)??  Compute: s + (a₁ + b₁): regroup.
    -- We show: s + (add a a') -- a ∈ subClosure, a' ∈ subClosure: not directly.
    -- Use: (s + a₁') hmm. Direct: add s (add a₁ b₁) = add (add s a₁) b₁? no.
    -- s + a = a' and a' + b₁ = b₂  =>  s + (a + b₁) = b₂ (assoc/comm regroup).
    -- Also a + a₁ = a₂. Want witness pair in I with s + (first) = second.
    -- Take first := add a₂ b₁ ∈ I, second := add a₂ b₂ ∈ I? Check:
    -- s + (a₂ + b₁) = (s + a) + (a₁ + b₁)?? a₂ = a + a₁ so s + (a₂+b₁) = s + (a + (a₁+b₁)) = (s+a) + (a₁+b₁) = a' + (a₁ + b₁) = (a' + b₁) + a₁ = b₂ + a₁. Not in the right form unless add commutes: b₂ + a₁ = a₁ + b₂ hmm second must equal s + first exactly: s + (a₂ + b₁) = b₂ + a₁, and b₂ + a₁ = add b₂ a₁ ∈ I. Good: witness (add a₂ b₁, add b₂ a₁) with proof by regrouping.
    have hIadd := hI.2.1
    refine ⟨R.add a₂ b₁, hIadd a₂ ha₂ b₁ hb₁, R.add b₂ a₁, hIadd b₂ hb₂ a₁ ha₁, ?_⟩
    calc R.add s (R.add a₂ b₁)
        = R.add (R.add s a) (R.add a₁ b₁) := by
          rw [← h₁]
          calc R.add s (R.add (R.add a a₁) b₁)
              = R.add (R.add s (R.add a a₁)) b₁ := (R.add_assoc s (R.add a a₁) b₁).symm
            _ = R.add s (R.add a (R.add a₁ b₁)) := by rw [← R.add_assoc s a a₁, R.add_assoc (R.add s a) a₁ b₁, R.add_assoc s a (R.add a₁ b₁)]
            _ = R.add (R.add s a) (R.add a₁ b₁) := (R.add_assoc s a (R.add a₁ b₁)).symm
      _ = R.add (R.add a' b₁) a₁ := by
          rw [hsa]
          calc R.add a' (R.add a₁ b₁)
              = R.add a' (R.add b₁ a₁) := by rw [R.add_comm a₁ b₁]
            _ = R.add (R.add a' b₁) a₁ := (R.add_assoc a' b₁ a₁).symm
      _ = R.add b₂ a₁ := by rw [← h₂]

theorem semiprime_exchange (P : Set S) (hP : R.IsKIdeal P) :
    R.IsSemiprime P ↔ R.IsKSemiprime P := by
  obtain ⟨hPid, hPsub⟩ := hP
  constructor
  · intro h
    obtain ⟨-, hPne, hprime⟩ := h
    refine ⟨⟨hPid, hPsub⟩, hPne, ?_⟩
    intro I hI hprod
    exact hprime I hI.1 hprod
  · intro h
    obtain ⟨-, hPne, hkprime⟩ := h
    refine ⟨hPid, hPne, ?_⟩
    intro I hI hprod
    -- apply k-semiprime to subClosure I, a k-ideal, whose square lies in P
    have hsubI : R.IsKIdeal (R.subClosure I) := subClosure_isKIdeal R hI
    have hprodsub : R.prod (R.subClosure I) (R.subClosure I) ⊆ P := by
      intro z hz
      induction hz with
      | mul hs ht => exact subClosure_prod_subset R hI ⟨hPid, hPsub⟩ hprod hs ht
      | add _ _ ih1 ih2 => exact hPid.2.1 _ ih1 _ ih2
    have hmem : R.subClosure I ⊆ P := hkprime _ hsubI hprodsub
    intro x hxI
    apply hmem
    -- x ∈ subClosure I since ... need witness: x + a = a + x? a ∈ I: add x a ∈ I, add a x = add x a by comm
    exact ⟨x, hxI, R.add x x, hI.2.1 x hxI x hxI, rfl⟩

end Lane164Abu

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (P : Set S)
    (hP : R.IsKIdeal P) :
    R.IsSemiprime P ↔ R.IsKSemiprime P :=
  Lane164Abu.semiprime_exchange R P hP
