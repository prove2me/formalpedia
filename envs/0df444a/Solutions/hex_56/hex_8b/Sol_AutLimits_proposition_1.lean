-- Prove2me | solution 1 for AutLimits.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:27:48.644238+00:00
-- url     : https://prove2.me/submissions/1176fab4-5ce5-4773-99cf-0bc1e28fd025

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_568bf2e2

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma qubitOf_inl' (i : Q) : qubitOf (Sum.inl i : Q ⊕ Q) = i := rfl
lemma qubitOf_inr' (i : Q) : qubitOf (Sum.inr i : Q ⊕ Q) = i := rfl

/-- Vectors supported in `A` form a submodule. -/
def suppSub (A : Set Q) : Submodule (ZMod 2) (BVec Q) where
  carrier := suppIn A
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    simp
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

lemma suppIn_apply {A : Set Q} {v : BVec Q} (hv : v ∈ suppIn A) (p : Q ⊕ Q)
    (hp : qubitOf p ∉ A) : v p = 0 := by
  cases p with
  | inl i => exact (hv i hp).1
  | inr i => exact (hv i hp).2

end P2M_568bf2e2

open P2M_568bf2e2

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k r : ℕ} (C : StabilizerCode Q k)
    (H : Matrix (Fin r) (Q ⊕ Q) (ZMod 2)) (hr : r + k = Fintype.card Q)
    (hind : LinearIndependent (ZMod 2) H)
    (hspan : Submodule.span (ZMod 2) (Set.range H) = C.space) :
    IsDecomposable C ↔ ∃ A : Finset Q, A.Nonempty ∧ Aᶜ.Nonempty ∧
      Submodule.span (ZMod 2)
          (Set.range fun j => fun p => if qubitOf p ∈ A then H j p else 0) ≤ C.space ∧
      Submodule.span (ZMod 2)
          (Set.range fun j => fun p => if qubitOf p ∈ Aᶜ then H j p else 0) ≤ C.space := by
  constructor
  · rintro ⟨A, hA, hAc, SA, SB, hSA, hSB, hC⟩
    classical
    have hrow : ∀ j, ∃ a ∈ SA, ∃ b ∈ SB, a + b = H j := by
      intro j
      have : H j ∈ C.space := by
        rw [← hspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      rw [hC] at this
      exact Submodule.mem_sup.mp this
    refine ⟨A.toFinset, ?_, ?_, ?_, ?_⟩
    · simpa using hA
    · obtain ⟨i, hi⟩ := hAc
      exact ⟨i, by simpa using hi⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hrow j
      have : (fun p => if qubitOf p ∈ A.toFinset then H j p else 0) = a := by
        funext p
        by_cases hp : qubitOf p ∈ A
        · have hbp : b p = 0 := suppIn_apply (hSB hb) p (by simpa using hp)
          simp [Set.mem_toFinset, hp, ← hab, hbp]
        · have hap : a p = 0 := suppIn_apply (hSA ha) p hp
          simp [Set.mem_toFinset, hp, hap]
      beta_reduce
      rw [SetLike.mem_coe, this, hC]
      exact Submodule.mem_sup_left ha
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hrow j
      have : (fun p => if qubitOf p ∈ (A.toFinset)ᶜ then H j p else 0) = b := by
        funext p
        by_cases hp : qubitOf p ∈ A
        · have hbp : b p = 0 := suppIn_apply (hSB hb) p (by simpa using hp)
          simp [Set.mem_toFinset, hp, hbp]
        · have hap : a p = 0 := suppIn_apply (hSA ha) p hp
          simp [Set.mem_toFinset, hp, ← hab, hap]
      beta_reduce
      rw [SetLike.mem_coe, this, hC]
      exact Submodule.mem_sup_right hb
  · rintro ⟨A, hA, hAc, h1, h2⟩
    refine ⟨(A : Set Q), by simpa using hA, ?_,
      Submodule.span (ZMod 2)
          (Set.range fun j => fun p => if qubitOf p ∈ A then H j p else 0),
      Submodule.span (ZMod 2)
          (Set.range fun j => fun p => if qubitOf p ∈ Aᶜ then H j p else 0), ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hAc
      exact ⟨i, by simpa using hi⟩
    · intro v hv
      have : Submodule.span (ZMod 2)
          (Set.range fun j => fun p => if qubitOf p ∈ A then H j p else 0) ≤ suppSub (A : Set Q) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩ i hi
        simp only [Finset.mem_coe] at hi
        simp [qubitOf_inl', qubitOf_inr', hi]
      exact this hv
    · intro v hv
      have : Submodule.span (ZMod 2)
          (Set.range fun j => fun p => if qubitOf p ∈ Aᶜ then H j p else 0) ≤
            suppSub ((A : Set Q)ᶜ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩ i hi
        simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hi
        simp [qubitOf_inl', qubitOf_inr', hi]
      exact this hv
    · apply le_antisymm
      · rw [← hspan, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hsplit : H j = (fun p => if qubitOf p ∈ A then H j p else 0) +
            (fun p => if qubitOf p ∈ Aᶜ then H j p else 0) := by
          funext p
          by_cases hp : qubitOf p ∈ A <;> simp [hp]
        rw [SetLike.mem_coe, hsplit]
        exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩)
          (Submodule.subset_span ⟨j, rfl⟩)
      · exact sup_le h1 h2
