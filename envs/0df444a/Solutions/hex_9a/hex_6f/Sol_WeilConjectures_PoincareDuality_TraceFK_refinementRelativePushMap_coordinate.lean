-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:24:17.154895+00:00
-- url     : https://prove2.me/submissions/0e7eb390-32c8-4b36-a93e-3a27f3ef4029

import Mathlib
import Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush
import Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_coordinate`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

local notation "G" => (Functor.obj (PB (j ≫ (r ≫ p)) ⋙ shriek j) F)
local notation "G₀" => (Functor.obj (PB (j' ≫ p) ⋙ shriek j') F)

private theorem compose_projections {C : Type*} [Category* C] {A B C₀ D E H I : C}
    (a : A ⟶ B) (b : B ⟶ C₀) (c : C₀ ⟶ D)
    (q : B ⟶ E) (m : E ⟶ D) (q' : A ⟶ H) (v : H ⟶ E)
    (e : H ⟶ I) (f : I ⟶ D)
    (h₁ : b ≫ c = q ≫ m) (h₂ : a ≫ q = q' ≫ v) (h₃ : v ≫ m = e ≫ f) :
    (a ≫ b) ≫ c = q' ≫ e ≫ f := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, h₃]

set_option backward.isDefEq.respectTransparency.types false in

/-- The refinement comparison in coordinates -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt (r ≫ p) s) :
    let u : FibPt p s := ⟨t.val ≫ r, (Category.assoc _ _ _).trans t.property⟩
    (Scheme.pointSmallEtale s).sheafFiber.map (refinementRelativePushMap j j' h p F) ≫
      stalkMap (r ≫ p) s G t =
    stalkMap p s G₀ u ≫ (sheafFiberPullbackIso r t.val).hom.app G₀ ≫
      (Scheme.pointSmallEtale t.val).sheafFiber.map (refinementRelativePullMap j j' h p F) := by
  intro u
  let S := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let T := (Scheme.pointSmallEtale u.val).sheafFiber (A := Ab.{1})
  let W := (Scheme.pointSmallEtale t.val).sheafFiber (A := Ab.{1})
  let e := refinementRelativePullMap j j' h p F
  let b := (smallEtalePullbackPushforwardAdjunction r).unit.app G₀ ≫ (PF r).map e
  let c := (smallEtalePushforwardComp r p).hom.app G
  let q := stalkMap p s ((PF r).obj G) u
  let m := stalkMap r u.val G ⟨t.val, rfl⟩
  let z := stalkMap (r ≫ p) s G t
  let q' := stalkMap p s G₀ u
  let a := (sheafFiberPullbackIso r t.val).hom.app G₀
  have h₁ : S.map c ≫ z = q ≫ m := stalkMap_comp r p s t G
  have h₂ : S.map ((PF p).map b) ≫ q = q' ≫ T.map b :=
    CurveTrace.finiteStalkMap_naturality p s b u
  have h₃ : T.map b ≫ m = a ≫ W.map e := stalkMap_pullback_adjoint r e t.val
  change S.map ((PF p).map b ≫ c) ≫ z = q' ≫ a ≫ W.map e
  exact (congrArg (· ≫ z) (S.map_comp ((PF p).map b) c)).trans
    (compose_projections (S.map ((PF p).map b)) (S.map c) z q m q' (T.map b) a (W.map e)
      h₁ h₂ h₃)

end WeilConjectures.PoincareDuality.TraceFK
end

end
