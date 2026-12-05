-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:10.468367+00:00
-- url     : https://prove2.me/submissions/31e25714-537f-413b-8c6b-ecedf7553422

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem muRestriction_phi {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : Y ⟶ X) (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    (h : f ≫ c = d) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (smallEtalePullback f).map (phi c n hζ) ≫ muRestriction f n =
      (constIso f (ZN n)).hom ≫ phi d n hζ := by
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hh : f ≫ c = d ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id, h]
  have hφ := flat_naturality f (phi c n hζ) (phi d n hζ)
    (betaConst f (ZN n)) (betaMu f n) (phi_betaMu f c d (RingHom.id k) hh n hζ hζ)
  rw [show flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom from
    ((adjG f).homEquiv _ _).symm_apply_apply _] at hφ
  exact hφ

set_option backward.isDefEq.respectTransparency false in

/-- Restriction of $\mu_n$ is compatible with composition -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (c : X ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (smallEtalePullbackComp g f).inv.app (mu X n) ≫ muRestriction (g ≫ f) n =
      (smallEtalePullback g).map (muRestriction f n) ≫ muRestriction g n := by
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  let I := smallEtalePullback g
  let J := smallEtalePullback f
  let K := smallEtalePullback (g ≫ f)
  let C := (smallEtalePullbackComp g f).inv
  let A := ZN n
  let a := phi c n hζ
  let b := phi (f ≫ c) n hζ
  let d := phi (g ≫ f ≫ c) n hζ
  have hF : J.map a ≫ muRestriction f n = (constIso f A).hom ≫ b :=
    muRestriction_phi f c (f ≫ c) rfl n hζ
  have hG : I.map b ≫ muRestriction g n = (constIso g A).hom ≫ d :=
    muRestriction_phi g (f ≫ c) (g ≫ f ≫ c) rfl n hζ
  have hFG : K.map a ≫ muRestriction (g ≫ f) n = (constIso (g ≫ f) A).hom ≫ d :=
    muRestriction_phi (g ≫ f) c (g ≫ f ≫ c) (Category.assoc _ _ _) n hζ
  have : IsIso a := inferInstanceAs (IsIso (phi c n hζ))
  apply (cancel_epi (I.map (J.map a))).mp
  change I.map (J.map a) ≫ C.app (mu X n) ≫ muRestriction (g ≫ f) n =
    I.map (J.map a) ≫ I.map (muRestriction f n) ≫ muRestriction g n
  have hC : I.map (J.map a) ≫ C.app (mu X n) = C.app (const X A) ≫ K.map a :=
    C.naturality a
  calc
    _ = C.app (const X A) ≫ (constIso (g ≫ f) A).hom ≫ d := by
      rw [reassoc_of% hC, hFG]
    _ = I.map (constIso f A).hom ≫ (constIso g A).hom ≫ d := by
      rw [reassoc_of% (constIso_comp_hom f g A)]
    _ = _ := by
      rw [← hG, ← I.map_comp_assoc, ← hF, I.map_comp_assoc]

end WeilConjectures.CurveTrace.Nonreduced
end

end
