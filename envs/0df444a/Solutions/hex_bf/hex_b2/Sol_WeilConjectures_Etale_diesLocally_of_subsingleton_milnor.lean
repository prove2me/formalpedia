-- Prove2me | solution 1 for WeilConjectures.Etale.diesLocally_of_subsingleton_milnor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:17.492733+00:00
-- url     : https://prove2.me/submissions/bbb6144e-e2ae-4cff-9f54-5fb29cd90e65

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
import Theorems.hex_b0.hex_b2.Thm_WeilConjectures_Etale_pullbackH_eq_zero_of_free_comp_eq_zero
import Theorems.hex_5f.hex_99.Thm_WeilConjectures_Etale_subsingleton_target_of_milnor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.diesLocally_of_subsingleton_milnor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

/-- Vanishing on the Milnor fibre gives local vanishing -/
theorem _root_.solution (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (milnorRing t f a)) (const _ Λ) v)) :
    DiesLocally t f a Λ v := by
  intro N x
  have hsub := subsingleton_target_of_milnor t f a Λ v h N
  let g := pullback.fst (N.u ≫ f) t
  let Y' := fib t (N.u ≫ f)
  let G := const Y' Λ
  let ŷ := (Ext.mk₀ (freeSheafTerminalIso (smallEtaleSiteTopology Y') (termIsTerminal Y')).hom).comp
    x (zero_add v)
  let T := termObj N.U
  let β := (termIsTerminal Y').from ((smallEtaleBaseChange g).obj T)
  let y₀ : ToType ((relHPre g v G).obj (op T)) :=
    (Ext.mk₀ ((freeSheafFunctor _).map β)).comp ŷ (zero_add v)
  let pt : (Scheme.pointSmallEtale N.l).fiber.obj T := Over.homMk N.l (by simp [T])
  have hz : (Scheme.pointSmallEtale N.l).toPresheafFiber T pt (relHPre g v G) y₀ =
      (Scheme.pointSmallEtale N.l).toPresheafFiber T pt (relHPre g v G) 0 := by
    apply (ShStalk.fiberEquiv N.l g v G).injective
    exact Subsingleton.elim _ _
  obtain ⟨V, c, y, hy, hc⟩ :=
    ((Scheme.pointSmallEtale N.l).toPresheafFiber_eq_iff' T pt y₀ 0).1 hz
  rw [map_zero] at hc
  have hc' : (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology Y')).map
      ((termIsTerminal Y').from ((smallEtaleBaseChange g).obj V)))).comp ŷ (zero_add v) = 0 := by
    have hβ : (smallEtaleBaseChange g).map c ≫ β =
        (termIsTerminal Y').from ((smallEtaleBaseChange g).obj V) := (termIsTerminal Y').hom_ext _ _
    rw [← hβ, CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc]
    exact hc
  have hpb := pullbackH_eq_zero_of_free_comp_eq_zero ((smallEtaleBaseChange g).obj V) Λ v x hc'
  have hw : y.left ≫ V.hom = N.l := Over.w y
  refine ⟨V.left, V.hom, V.prop, y.left, hw, ?_⟩

  let ψ : fib t (V.hom ≫ N.u ≫ f) ⟶ Y' :=
    pullback.lift (pullback.fst _ _ ≫ V.hom) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hψ1 : ψ ≫ pullback.fst (N.u ≫ f) t = pullback.fst _ _ ≫ V.hom := pullback.lift_fst _ _ _
  have hψ2 : ψ ≫ pullback.snd (N.u ≫ f) t = pullback.snd _ _ := pullback.lift_snd _ _ _
  let ι : fib t (V.hom ≫ N.u ≫ f) ⟶ pullback V.hom g :=
    pullback.lift (pullback.fst _ _) ψ (by rw [hψ1])
  have hι : ι ≫ pullback.snd V.hom g = ψ := pullback.lift_snd _ _ _
  have hfac : fibMap t (N.u ≫ f) V.hom = ι ≫ pullback.snd V.hom g := by
    rw [hι]
    apply pullback.hom_ext
    · rw [hψ1]; simp only [fibMap, pullback.lift_fst]
    · rw [hψ2]; simp only [fibMap, pullback.lift_snd, Category.comp_id]
  have hpb' : pullbackH (pullback.snd V.hom g) Λ v x = 0 := hpb
  rw [hfac, pullbackH_comp, hpb', map_zero]

end WeilConjectures.Etale
end

end
