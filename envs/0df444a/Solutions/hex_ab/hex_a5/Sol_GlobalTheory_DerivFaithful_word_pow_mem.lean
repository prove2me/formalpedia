-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.word_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:11.817006+00:00
-- url     : https://prove2.me/submissions/c5c96651-74b9-47b8-ad66-8a7899e1be05

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_b4.hex_89.Thm_GlobalTheory_DerivFaithful_der_pow_mem
import Theorems.hex_cd.hex_4f.Thm_GlobalTheory_DerivFaithful_wordProd_cons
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
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y) (I : Ideal A) :
    ∀ (w : List ι) (m : ℕ), ∀ x ∈ I ^ (m + w.length), π (wordProd e w) x ∈ I ^ m := by
  intro w
  induction w with
  | nil => intro m x hx; simpa [wordProd] using hx
  | cons k w ih =>
    intro m x hx
    rw [wordProd_cons, map_mul, Module.End.mul_apply]
    apply der_pow_mem (π (e k)) (hder k) I m
    apply ih (m + 1)
    have : m + (k :: w).length = m + 1 + w.length := by simp; omega
    rw [this] at hx; exact hx
