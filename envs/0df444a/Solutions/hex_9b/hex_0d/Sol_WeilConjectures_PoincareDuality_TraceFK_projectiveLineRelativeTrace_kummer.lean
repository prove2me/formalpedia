-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.projectiveLineRelativeTrace_kummer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:28:47.832497+00:00
-- url     : https://prove2.me/submissions/a86fdb0e-c60f-4a65-9553-8bccb85ef78e

import Mathlib
import Definitions.hex_bb.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineRelativeTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.projectiveLineRelativeTrace_kummer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.HigherDirectImage.Sp (constGerm tP)
open GrothendieckTopology

namespace WeilConjectures.PoincareDuality.TraceFK

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A))

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative trace of the Kummer class -/
theorem _root_.solution
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    (Scheme.pointSmallEtale s).sheafFiber.map
      (projectiveLineRelativeTrace K m hζ hu hm hmA)
      ((Scheme.pointSmallEtale s).toPresheafFiber (topEtale _) (tP s)
        ((higherDirectImage (P1.π A) 2).obj (constZN (P1 A) m)).obj
        (higherGlobalSection (P1.π A) 2 (projectiveLineKummerClass A m hζ hu hm))) =
      -constGerm s (ZN.{0} m) ⟨1⟩ := by
  let F := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let e := projectiveLineKummerMap A m hζ hu hm
  let τ := projectiveLineRelativeTrace K m hζ hu hm hmA
  have he : IsIso e := isIso_projectiveLineKummerMap K m hζ hu hm hmA
  have hc : e ≫ τ = -𝟙 _ := by
    change e ≫ (-(inv e)) = _
    rw [Preadditive.comp_neg, IsIso.hom_inv_id]
  rw [← projectiveLineKummerMap_germ_one A s m hζ hu hm]
  change F.map τ (F.map e (constGerm s (ZN.{0} m) ⟨1⟩)) = _
  have hh : F.map e ≫ F.map τ = -𝟙 _ := by
    rw [← Functor.map_comp, hc, Functor.map_neg, F.map_id (constZN (Spec (.of A)) m)]
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom hh _).trans rfl)

end WeilConjectures.PoincareDuality.TraceFK
end

end
