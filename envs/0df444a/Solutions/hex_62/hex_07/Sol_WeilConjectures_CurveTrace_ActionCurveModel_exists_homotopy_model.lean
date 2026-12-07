-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ActionCurveModel.exists_homotopy_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:39:26.004852+00:00
-- url     : https://prove2.me/submissions/8907ae04-753c-49a8-bae6-6085f439ae8f

import Mathlib
import Theorems.hex_40.hex_ad.Thm_WeilConjectures_CurveTrace_ActionCurveModel_exists_perfect_model

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ActionCurveModel.exists_homotopy_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.ActionCurveModel

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G : Type} [Group G] [Finite G] (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) [NeZero n] (hA : n • 𝟙 A.V = 0)
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))
  (hc : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)

include c hi hc hn in
/-- A homotopy-equivalent perfect model of the group complex -/
theorem _root_.solution :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ),
      Nonempty (HomotopyEquiv P (complex A n hA)) ∧
        (∀ i, Finite (P.X i)) ∧
          (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
            (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by
  let B := MonoidAlgebra (ZMod n) G
  let : Finite B := GroupAlgebra.finiteAlgebra (ZMod n) G
  obtain ⟨P, f, hf, hfinite, hprojective, hs⟩ := exists_perfect_model c A n hA hi hc hn
  let (i : ℤ) : Finite (P.X i) := hfinite i
  let (i : ℤ) : Module.Projective B (P.X i) := hprojective i
  let (i : ℤ) : Module.Injective B (P.X i) :=
    GroupAlgebra.finite_injective_of_projective_large n G (P.X i)
  let (i : ℤ) : Injective (P.X i) := Module.injective_object_of_injective_module B _
  let : P.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff P 0).2 (fun i h => hs i (Or.inl h))
  let : P.IsKInjective := CochainComplex.isKInjective_of_injective P 0
  let (i : ℤ) : Injective ((complex A n hA).X i) :=
    Godement.Normalized.group_injective X A.V n hA A.ρ i hi
  let : (complex A n hA).IsStrictlyGE 0 := by
    unfold complex Godement.Normalized.groupComplex
    infer_instance
  let : (complex A n hA).IsKInjective := CochainComplex.isKInjective_of_injective (complex A n hA) 0
  obtain ⟨e, _⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 hf
  exact ⟨P, ⟨e⟩, hfinite, hprojective, hs⟩

end WeilConjectures.CurveTrace.ActionCurveModel
end

end
