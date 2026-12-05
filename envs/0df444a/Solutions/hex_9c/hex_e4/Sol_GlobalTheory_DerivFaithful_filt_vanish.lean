-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.filt_vanish
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:38.310977+00:00
-- url     : https://prove2.me/submissions/a9845fa5-797c-4f7b-862b-9ee7a0b5a1f5

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_ab.hex_a5.Thm_GlobalTheory_DerivFaithful_word_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
theorem solution (e : ι → U) (π : U →ₐ[ℂ] Module.End ℂ A)
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y) (χ : A →ₐ[ℂ] ℂ)
    (d : ℕ) : ∀ u ∈ filt e d, ∀ x ∈ (RingHom.ker χ) ^ (d + 1), χ (π u x) = 0 := by
  let S : Submodule ℂ U :=
    { carrier := {u | ∀ x ∈ (RingHom.ker χ) ^ (d + 1), χ (π u x) = 0}
      add_mem' := by
        intro p q hp hq x hx
        simp [hp x hx, hq x hx]
      zero_mem' := by intro x _; simp
      smul_mem' := by
        intro c p hp x hx
        simp [hp x hx] }
  have h : filt e d ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩ x hx
    have hx' : x ∈ (RingHom.ker χ) ^ (1 + l.length) := Ideal.pow_le_pow_right (by omega) hx
    have := word_pow_mem e π hder (RingHom.ker χ) l 1 x hx'
    simpa using this
  intro u hu
  exact h hu
