-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.frame_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:19.113022+00:00
-- url     : https://prove2.me/submissions/fbab3a87-ec03-4859-a5c0-ad47c65f129c

import Mathlib
import Definitions.hex_7c.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
import Theorems.hex_38.hex_be.Thm_WeilConjectures_TraceFormula_Finiteness_frame_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.frame_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

/-- Every frame comes from the descended cover -/
theorem _root_.solution (hx : IsFrame x) {z : M₀ →+ Γs L (obj θ (Cf hx))}
    (hz : frRes z (pf hx) = zS hx) {W : Z.Etale} (f : M₀ →+ Γs L W) (hf' : IsFrame f) :
    ∃ t : W ⟶ obj θ (Cf hx), frRes z t = f := by
  let r := rS θ S W
  let k := kS θ S W
  let δ := dlt (hx.restrict k) (hf'.restrict r)

  let τl : (WS θ S W).left ⟶ (obj θ (S ⊗[R] Cf hx)).left :=
    glueLC δ fun a ↦ k.left ≫ (sigA (θ := θ) hx a).left
  have hτw : τl ≫ (obj θ (S ⊗[R] Cf hx)).hom = (WS θ S W).hom := by
    refine glueLC_comp_eq δ _ _ _ fun a ↦ ?_
    rw [Category.assoc, MorphismProperty.Over.w (sigA (θ := θ) hx a)]
    exact MorphismProperty.Over.w k
  let τ : WS θ S W ⟶ obj θ (S ⊗[R] Cf hx) := MorphismProperty.Over.homMk τl hτw trivial
  have hτq : τ ≫ qf hx = k := by
    apply MorphismProperty.Over.Hom.ext
    change τl ≫ (qf hx).left = k.left
    refine glueLC_comp_eq δ _ _ _ fun a ↦ ?_
    rw [Category.assoc]
    have := congrArg (fun m ↦ m.left) (sigA_qf (θ := θ) hx a)
    change (sigA (θ := θ) hx a).left ≫ (qf hx).left = 𝟙 _ at this
    rw [this, Category.comp_id]
  have hτh : lcComap τ (hf hx) = δ := by
    refine LocallyConstant.ext fun y ↦ ?_
    change hf hx (τl y) = δ y
    rw [glueLC_apply]
    exact hf_sigA hx (δ y) _

  let τ' := τ ≫ pf hx
  have hτ' : frRes z τ' = frRes f r := by
    rw [← frRes_frRes, hz, frRes_zS, hτq, hτh]
    exact frSmul_dlt _ _

  let f₁ := f₁S θ S W
  let k1 := pullback.fst f₁ f₁
  let k2 := pullback.snd f₁ f₁
  let Ko : Z.Etale := Scheme.Etale.mk (k1 ≫ f₁ ≫ W.hom)
  let k1o : Ko ⟶ WS θ S W := MorphismProperty.Over.homMk k1 rfl trivial
  let k2o : Ko ⟶ WS θ S W := MorphismProperty.Over.homMk k2 (by
    change k2 ≫ f₁ ≫ W.hom = k1 ≫ f₁ ≫ W.hom
    rw [pullback.condition_assoc]) trivial
  have hk12 : k1o ≫ r = k2o ≫ r := MorphismProperty.Over.Hom.ext (by
    change k1 ≫ f₁ = k2 ≫ f₁
    exact pullback.condition)
  have h2 : k1 ≫ τ'.left = k2 ≫ τ'.left := by
    have := frame_injective hx hz (k1o ≫ τ') (k2o ≫ τ') (by
      rw [← frRes_frRes z τ' k1o, ← frRes_frRes z τ' k2o, hτ', frRes_frRes, frRes_frRes, hk12])
    exact congrArg (fun k ↦ k.left) this
  let σ := EffectiveEpi.desc f₁ τ'.left (fun {T} g₁ g₂ hg ↦ by
    calc g₁ ≫ τ'.left = (pullback.lift g₁ g₂ hg ≫ k1) ≫ τ'.left := by rw [pullback.lift_fst]
      _ = (pullback.lift g₁ g₂ hg ≫ k2) ≫ τ'.left := by rw [Category.assoc, Category.assoc, h2]
      _ = g₂ ≫ τ'.left := by rw [pullback.lift_snd])
  have hσ : f₁ ≫ σ = τ'.left := EffectiveEpi.fac f₁ τ'.left _
  have hσw : σ ≫ (obj θ (Cf hx)).hom = W.hom := by
    rw [← cancel_epi f₁, reassoc_of% hσ]
    exact MorphismProperty.Over.w τ'
  let t : W ⟶ obj θ (Cf hx) := MorphismProperty.Over.homMk σ hσw trivial
  have hrt : r ≫ t = τ' := MorphismProperty.Over.Hom.ext hσ
  refine ⟨t, ?_⟩
  ext m
  apply eq_of_single L r (range_rS θ S W)
  have := DFunLike.congr_fun hτ' m
  rw [← hrt, ← frRes_frRes] at this
  exact this

end WeilConjectures.TraceFormula.Finiteness
end

end
