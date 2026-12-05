-- Prove2me | solution 1 for WeilConjectures.Etale.quotientTensorIncludeRight_ker
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:59.532743+00:00
-- url     : https://prove2.me/submissions/adb6d533-ebbd-4262-8515-bb1fd8d623fe

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.quotientTensorIncludeRight_ker`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial Set Topology
open scoped TensorProduct

namespace WeilConjectures.Etale

universe u

variable {A : Type u} [CommRing A]

/-- The kernel of $B\to(A/I)\otimes_A B$ is the extended ideal $IB$ -/
theorem _root_.solution
    {B : Type u} [CommRing B] [Algebra A B] (I : Ideal A) :
    RingHom.ker (Algebra.TensorProduct.includeRight.toRingHom :
      B →+* (A ⧸ I) ⊗[A] B) = I.map (algebraMap A B) := by
  ext b
  change (1 ⊗ₜ[A] b : (A ⧸ I) ⊗[A] B) = 0 ↔ b ∈ I.map (algebraMap A B)
  let E := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  constructor
  · intro hb
    have hE : E (Ideal.Quotient.mk (I.map (algebraMap A B)) b) = E 0 := by
      simpa [E] using hb
    exact Ideal.Quotient.eq_zero_iff_mem.mp (E.injective hE)
  · intro hb
    have hq : Ideal.Quotient.mk (I.map (algebraMap A B)) b = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hb
    calc
      1 ⊗ₜ[A] b = E (Ideal.Quotient.mk (I.map (algebraMap A B)) b) := by simp [E]
      _ = E 0 := congrArg E hq
      _ = 0 := map_zero E

end WeilConjectures.Etale
end

end
