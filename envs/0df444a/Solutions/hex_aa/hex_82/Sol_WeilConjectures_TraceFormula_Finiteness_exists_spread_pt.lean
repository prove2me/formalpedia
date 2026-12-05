-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_spread_pt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:27.428828+00:00
-- url     : https://prove2.me/submissions/0eb439f9-745e-4ed2-a95a-4c047c430d19

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Theorems.hex_c0.hex_ba.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_spread
import Theorems.hex_62.hex_d6.Thm_WeilConjectures_TraceFormula_Finiteness_exists_field_point_through

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_spread_pt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField

set_option maxHeartbeats 1600000 in
include c in

/-- Étale neighbourhoods of the generic fibre spread out over the curve -/
theorem _root_.solution {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {B : CommRingCat.{0}} (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale) [IsDomain B]
    {W : (Spec X.functionField).Etale}
    (ψ : W ⟶ (smallEtaleBaseChange (genericMap X)).obj (chart hU φ hφ))
    (w : (Scheme.pointSmallEtale ξ).fiber.obj W) :
    ∃ (V' : X.Etale) (f : V' ⟶ chart hU φ hφ)
      (ρ : (smallEtaleBaseChange (genericMap X)).obj V' ⟶ W)
      (v' : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj V'),
      ρ ≫ ψ = (smallEtaleBaseChange (genericMap X)).map f ∧
      (Scheme.pointSmallEtale ξ).fiber.map ρ
        (liftPt (genericMap X) (ξ ≫ genericMap X) ⟨ξ, rfl⟩ v') = w := by
  letI := φ.hom.toAlgebra
  haveI : Algebra.Etale Γ(X, U) B := hφ
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨M, _, _, _, _, φM, w', hw'⟩ := exists_field_point_through X.functionField W w.left
  let χ : etaleObj X.functionField M ⟶ etaleObj X.functionField (X.functionField ⊗[Γ(X, U)] B) :=
    φM ≫ ψ ≫ (chartFibreObjIso hU φ hφ).hom
  let r : CommRingCat.of (X.functionField ⊗[Γ(X, U)] B) ⟶ CommRingCat.of M :=
    Spec.preimage χ.left
  have hr : Spec.map r = χ.left := Spec.map_preimage _
  letI : Algebra (X.functionField ⊗[Γ(X, U)] B) M := r.hom.toAlgebra
  have hKr : CommRingCat.ofHom (algebraMap X.functionField (X.functionField ⊗[Γ(X, U)] B)) ≫ r =
      CommRingCat.ofHom (algebraMap X.functionField M) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hr]
    exact MorphismProperty.Over.w χ
  haveI : IsScalarTower X.functionField (X.functionField ⊗[Γ(X, U)] B) M :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hKr).symm
  haveI : FiniteDimensional (X.functionField ⊗[Γ(X, U)] B) M :=
    FiniteDimensional.right X.functionField _ M
  haveI : Algebra.IsSeparable (X.functionField ⊗[Γ(X, U)] B) M :=
    Algebra.isSeparable_tower_top_of_isSeparable X.functionField _ M
  have hχ : etaleHom X.functionField (X.functionField ⊗[Γ(X, U)] B) M = χ := by
    refine MorphismProperty.Over.Hom.ext ?_
    rw [etaleHom_left, ← hr]
    rfl
  obtain ⟨V', f, ι, hι⟩ := exists_chart_spread c hU φ hφ M
  have hφψ : φM ≫ ψ = ι.inv ≫ (smallEtaleBaseChange (genericMap X)).map f := by
    rw [← cancel_mono (chartFibreObjIso hU φ hφ).hom, Category.assoc, Category.assoc, hι, hχ]
  have hw'' : w' ≫ (etaleObj X.functionField M).hom = ξ := by
    rw [← MorphismProperty.Over.w φM, ← Category.assoc, hw']
    exact Over.w w
  let w'' : (Scheme.pointSmallEtale ξ).fiber.obj (etaleObj X.functionField M) := Over.homMk w' hw''
  let q := (Scheme.pointSmallEtale ξ).fiber.map ι.inv w''
  have hq : q.left ≫ pullback.snd V'.hom (genericMap X) = ξ := Over.w q
  let v' : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj V' :=
    Over.homMk (q.left ≫ pullback.fst V'.hom (genericMap X)) (by
      change (q.left ≫ pullback.fst V'.hom (genericMap X)) ≫ V'.hom = ξ ≫ genericMap X
      rw [Category.assoc, pullback.condition, ← Category.assoc, hq])
  have hl : liftPt (genericMap X) (ξ ≫ genericMap X) ⟨ξ, rfl⟩ v' = q := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (fibLift_fst (genericMap X) (ξ ≫ genericMap X) v'.left (Over.w v') ⟨ξ, rfl⟩).trans rfl
    · exact (fibLift_snd (genericMap X) (ξ ≫ genericMap X) v'.left (Over.w v') ⟨ξ, rfl⟩).trans
        hq.symm
  have hι' : ι.inv.left ≫ ι.hom.left = 𝟙 _ := congrArg (fun a ↦ a.left) ι.inv_hom_id
  refine ⟨V', f, ι.hom ≫ φM, v', ?_, ?_⟩
  · rw [Category.assoc, hφψ, Iso.hom_inv_id_assoc]
  · rw [hl]
    apply Over.OverMorphism.ext
    change (w' ≫ ι.inv.left) ≫ ι.hom.left ≫ φM.left = w.left
    rw [Category.assoc, ← Category.assoc ι.inv.left, hι', Category.id_comp]
    exact hw'

end WeilConjectures.TraceFormula.Finiteness
end

end
