-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_perfect_model_of_last_cycles
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T23:03:55.703401+00:00
-- url     : https://prove2.me/submissions/fbe3a967-13cb-46d2-89fa-c9c9d7cd5db6

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Theorems.hex_14.hex_b1.Thm_WeilConjectures_CurveTrace_exists_finite_projective_model

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.exists_perfect_model_of_last_cycles`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
  [K.IsStrictlyGE 0] [K.IsLE 2]

/-- A perfect model from injective terms and injective top cycles -/
theorem _root_.solution
    (hinj : ∀ i, Injective (K.X i))
    (hcycles : Module.Injective (MonoidAlgebra (ZMod n) G) (LinearMap.ker (K.d 2 3).hom))
    (hfinite : ∀ q : ℕ, Finite (K.homology (q : ℤ))) :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (f : P ⟶ K), QuasiIso f ∧ (∀ i, Finite (P.X i)) ∧
        (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
          (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by
  let A := MonoidAlgebra (ZMod n) G
  let B := K.truncLE 2
  have hz (i : ℤ) (hi : i < 0 ∨ 2 < i) : IsZero (B.X i) := by
    rcases hi with hi | hi
    · exact IsZero.of_iso (K.isZero_of_isStrictlyGE 0 i hi) (K.truncLEXIso 2 i (by omega))
    · exact B.isZero_of_isStrictlyLE 2 i hi
  have hf (i : ℤ) : Finite (B.homology i) := by
    by_cases hi : i < 0
    · let : Subsingleton (B.homology i) :=
        ModuleCat.subsingleton_of_isZero (ExactAt.of_isZero (hz i (Or.inl hi))).isZero_homology
      infer_instance
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      let : Finite (K.homology (q : ℤ)) := hfinite q
      exact Finite.of_equiv _ (isoOfQuasiIsoAt (K.ιTruncLE 2) (q : ℤ)).symm.toLinearEquiv.toEquiv
  have hi (i : ℤ) : Injective (B.X i) := by
    rcases lt_trichotomy i 2 with hi | rfl | hi
    · exact Injective.of_iso (K.truncLEXIso 2 i hi).symm (hinj i)
    · let : Module.Injective A (LinearMap.ker (K.d 2 3).hom) := hcycles
      let e := K.truncLEXIsoCycles 2 ≪≫
        (ShortComplex.cyclesFunctor (ModuleCat.{1} A)).mapIso
          (K.isoSc' 1 2 3 (by simp) (by simp)) ≪≫
        (K.sc' 1 2 3).cyclesIsoKernel ≪≫ ModuleCat.kernelIsoKer (K.d 2 3)
      exact Injective.of_iso e.symm (Module.injective_object_of_injective_module A _)
    · exact (B.isZero_of_isStrictlyLE 2 i hi).injective
  obtain ⟨P, e, hP, hp, hzero⟩ := exists_finite_projective_model n G B hi hz hf
  exact ⟨P, e.hom ≫ K.ιTruncLE 2, inferInstance, hP, hp, hzero⟩

end WeilConjectures.CurveTrace
end

end
