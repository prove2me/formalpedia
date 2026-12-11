-- Prove2me | solution 1 for Abuhlail2026.cor_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:59:52.378077+00:00
-- url     : https://prove2.me/submissions/c4033865-b889-42f6-857e-7dfd012faa40

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Abuhlail2026

open Demiring

variable {S : Type*} (R : Demiring S)

/-! Auxiliary lemmas about products of ideals. -/

theorem mem_prod_of_mem' {A B : Set S} {x y : S} (hx : x ∈ A) (hy : y ∈ B) :
    R.mul x y ∈ R.prod A B :=
  InProd.mul hx hy

theorem inProd_subset {A B C : Set S} (hC : R.IsIdeal C)
    (hgen : ∀ x ∈ A, ∀ y ∈ B, R.mul x y ∈ C) :
    R.prod A B ⊆ C := by
  obtain ⟨-, hCadd, -⟩ := hC
  intro z hz
  induction hz with
  | mul hx hy => exact hgen _ hx _ hy
  | add _ _ ih1 ih2 => exact hCadd _ ih1 _ ih2

namespace Demiring

/-- The auxiliary ideal `K_b = {x | ∀ s, x*(s*b) ∈ M}` for fixed `b`.
Right absorption is built into the quantifying over all `s`. -/
def auxIdeal (M : Set S) (b : S) : Set S :=
  {x | ∀ s, R.mul x (R.mul s b) ∈ M}

end Demiring

theorem isIdeal_auxIdeal {M : Set S} {b : S} (hM : R.IsIdeal M) :
    R.IsIdeal (R.auxIdeal M b) := by
  obtain ⟨hMne, hMadd, hMmul⟩ := hM
  refine ⟨?_, ?_, ?_⟩
  · -- nonempty: any element of M is in K (mul m z ∈ M for m ∈ M)
    obtain ⟨m, hm⟩ := hMne
    exact ⟨m, fun s => (hMmul (R.mul s b) m hm).2⟩
  · intro x hx y hy s
    have : R.mul (R.add x y) (R.mul s b) =
        R.add (R.mul x (R.mul s b)) (R.mul y (R.mul s b)) :=
      R.right_distrib x y _
    rw [this]
    exact hMadd _ (hx s) _ (hy s)
  · intro s x hx
    constructor
    · -- mul s x ∈ K: (s*x)*(t*b) = s*(x*(t*b)) ∈ M
      intro t
      have h1 : R.mul (R.mul s x) (R.mul t b) = R.mul s (R.mul x (R.mul t b)) :=
        R.mul_assoc s x (R.mul t b)
      rw [h1]
      exact (hMmul s _ (hx t)).1
    · -- mul x s ∈ K: (x*s)*(t*b) = x*((s*t)*b) and (s*t) ranges over all s'
      intro t
      have h1 : R.mul (R.mul x s) (R.mul t b) = R.mul x (R.mul (R.mul s t) b) := by
        rw [R.mul_assoc, R.mul_assoc s t b]
      rw [h1]
      exact hx (R.mul s t)

theorem mem_auxIdeal_of_mem {M : Set S} {b m : S} (hM : R.IsIdeal M) (hm : m ∈ M) :
    m ∈ R.auxIdeal M b := by
  intro s
  exact (hM.2.2 (R.mul s b) m hm).2

/-- If `M` is subtractive, so is `auxIdeal M b`: from `x + k = k'` with `k, k' ∈ K`
and `v := k*(s*b) ∈ M`, `x*(s*b) + v ∈ M` puts `x*(s*b)` in `subClosure M ⊆ M`. -/
theorem isSubtractive_auxIdeal {M : Set S} {b : S} (hM : R.IsIdeal M)
    (hMsub : R.IsSubtractive M) :
    R.IsSubtractive (R.auxIdeal M b) := by
  obtain ⟨-, hsub⟩ := hMsub
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := hM.1
    exact ⟨m, mem_auxIdeal_of_mem R hM hm⟩
  · intro x hx
    obtain ⟨k, hk, k', hk', hkk'⟩ := hx
    intro s
    -- mul x (s*b) + mul k (s*b) = mul k' (s*b) ∈ M, and mul k (s*b) ∈ M
    have hsum : R.add (R.mul x (R.mul s b)) (R.mul k (R.mul s b)) ∈ M := by
      have heq : R.add (R.mul x (R.mul s b)) (R.mul k (R.mul s b)) =
          R.mul (R.add x k) (R.mul s b) := (R.right_distrib x k _).symm
      rw [heq, hkk']
      exact hk' s
    have hmem : R.mul x (R.mul s b) ∈ R.subClosure M :=
      ⟨R.mul k (R.mul s b), hk s, R.mul k' (R.mul s b), hk' s, by
        rw [← R.right_distrib, hkk']⟩
    exact hsub hmem

/-- Maximal ideals in a unital demiring are prime.
Proof: if `I*J ⊆ M` but `a ∈ I \ M`, `b ∈ J \ M`, then
`K = {x | ∀ s, x*(s*b) ∈ M}` is an ideal containing `M` and `a ∉ M`,
so `K = univ` by maximality; then `e ∈ K` gives `b = e*b ∈ M`, contradiction. -/
theorem maximal_isPrime (hu : R.IsUnital) {M : Set S} (hM : R.IsMaximal M) :
    R.IsPrime M := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨hMideal, hMne, hMmax⟩ := hM
  refine ⟨hMideal, hMne, ?_⟩
  intro I J hI hJ hprod
  by_contra hcon
  push_neg at hcon
  obtain ⟨hIM, hJM⟩ := hcon
  obtain ⟨b, hbJ, hbM⟩ : ∃ b ∈ J, b ∉ M := by
    by_contra h; push_neg at h; exact hJM h
  obtain ⟨a, haI, haM⟩ : ∃ a ∈ I, a ∉ M := by
    by_contra h; push_neg at h; exact hIM h
  -- K is an ideal, M ⊆ K, a ∈ K
  have hKideal : R.IsIdeal (R.auxIdeal M b) := isIdeal_auxIdeal R hMideal
  have hMsubK : M ⊆ R.auxIdeal M b := fun m hm => mem_auxIdeal_of_mem R hMideal hm
  have haK : a ∈ R.auxIdeal M b := by
    intro s
    have heq : R.mul a (R.mul s b) = R.mul (R.mul a s) b := (R.mul_assoc a s b).symm
    rw [heq]
    have hasI : R.mul a s ∈ I := (hI.2.2 s a haI).2
    exact hprod (mem_prod_of_mem' R hasI hbJ)
  -- maximality: K = M or K = univ; a ∈ K \ M rules out K = M
  rcases hMmax _ hKideal hMsubK with hKM | hKuniv
  · exact haM (hKM ▸ haK)
  · -- e ∈ K, take s = e: mul e (mul e b) = mul e b = b ∈ M, contradiction
    have heK : e ∈ R.auxIdeal M b := hKuniv.symm ▸ Set.mem_univ e
    have := heK e
    rw [(he b).1, (he b).1] at this
    exact hbM this

/-- k-maximal ideals in a unital demiring are k-prime.
Same proof with `K` subtractive (from `M` subtractive), so `k`-maximality applies. -/
theorem kmaximal_isKPrime (hu : R.IsUnital) {M : Set S} (hM : R.IsKMaximal M) :
    R.IsKPrime M := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨hMkideal, hMne, hMmax⟩ := hM
  obtain ⟨hMideal, hMsub⟩ := hMkideal
  refine ⟨⟨hMideal, hMsub⟩, hMne, ?_⟩
  intro I J hI hJ hprod
  by_contra hcon
  push_neg at hcon
  obtain ⟨hIM, hJM⟩ := hcon
  obtain ⟨b, hbJ, hbM⟩ : ∃ b ∈ J, b ∉ M := by
    by_contra h; push_neg at h; exact hJM h
  obtain ⟨a, haI, haM⟩ : ∃ a ∈ I, a ∉ M := by
    by_contra h; push_neg at h; exact hIM h
  have hKideal : R.IsIdeal (R.auxIdeal M b) := isIdeal_auxIdeal R hMideal
  have hKsub : R.IsSubtractive (R.auxIdeal M b) := isSubtractive_auxIdeal R hMideal hMsub
  have hMkideal' : R.IsKIdeal (R.auxIdeal M b) := ⟨hKideal, hKsub⟩
  have hMsubK : M ⊆ R.auxIdeal M b := fun m hm => mem_auxIdeal_of_mem R hMideal hm
  have haK : a ∈ R.auxIdeal M b := by
    intro s
    have heq : R.mul a (R.mul s b) = R.mul (R.mul a s) b := (R.mul_assoc a s b).symm
    rw [heq]
    have hasI : R.mul a s ∈ I := (hI.1.2.2 s a haI).2
    exact hprod (mem_prod_of_mem' R hasI hbJ)
  rcases hMmax _ hMkideal' hMsubK with hKM | hKuniv
  · exact haM (hKM ▸ haK)
  · have heK : e ∈ R.auxIdeal M b := hKuniv.symm ▸ Set.mem_univ e
    have := heK e
    rw [(he b).1, (he b).1] at this
    exact hbM this

theorem cor_2_11 (hu : R.IsUnital) :
    (∀ M, R.IsMaximal M → R.IsPrime M) ∧ (∀ P, R.IsKMaximal P → R.IsKPrime P) :=
  ⟨fun M hM => maximal_isPrime R hu hM, fun P hP => kmaximal_isKPrime R hu hP⟩

end Abuhlail2026

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (hu : R.IsUnital) :
    (∀ M, R.IsMaximal M → R.IsPrime M) ∧ (∀ P, R.IsKMaximal P → R.IsKPrime P) :=
  Abuhlail2026.cor_2_11 R hu
