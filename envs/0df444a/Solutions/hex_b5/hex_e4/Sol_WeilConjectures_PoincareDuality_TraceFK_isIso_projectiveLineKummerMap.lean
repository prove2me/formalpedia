-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:13:26.36869+00:00
-- url     : https://prove2.me/submissions/3169cc44-b522-4a19-b3f8-eff9abf6dd16

import Mathlib
import Theorems.hex_86.hex_0e.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_projectiveLineKummerMap_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open GrothendieckTopology

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The Kummer map of the projective line is an isomorphism -/
theorem _root_.solution
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) :
    IsIso (projectiveLineKummerMap A m hζ hu hm) := by
  let S := Spec (.of A)
  let F := projectiveLineKummerMap A m hζ hu hm
  have hP := isConservative_pointSmallEtale_ulift (fun t : S ↦ algPt S t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default S t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : S ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt S t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map F) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt S t))).sheafFiber.map F)
    rw [Etale.isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    let Ω := AlgebraicClosure (S.residueField t)
    let ρ := (Spec.preimage (algPt S t)).hom
    letI : Algebra A Ω := ρ.toAlgebra
    have h := P1.isPullback_bcMap A Ω
    have hb := bijective_projectiveLineKummerMap_stalk K ρ h m hζ hu hm hmA
    have e : Spec.map (CommRingCat.ofHom ρ) = algPt S t := Spec.map_preimage _
    rw [e] at hb
    exact hb
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso F

end WeilConjectures.PoincareDuality.TraceFK
end

end
