-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:11.103657+00:00
-- url     : https://prove2.me/submissions/24403990-3eef-4f9f-9558-04c4c01c3ecd

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

include hgc in

lemma toGamma_semilinear {U : Y.Etale} {U' : Y'.Etale} (h : U'.left ⟶ U.left)
    (hh : h ≫ U.hom = U'.hom ≫ g) (a : K) :
    h.appTop (toGamma c U a) = toGamma c' U' (ρ a) := by
  simp only [toGamma, RingHom.coe_comp, Function.comp_apply]
  have key : ∀ {A B C : Scheme.{0}} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (x : Γ(C, ⊤)),
      f₁.appTop (f₂.appTop x) = (f₁ ≫ f₂).appTop x := fun f₁ f₂ x ↦ by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [key, ← Category.assoc, hh, Category.assoc, hgc, ← Category.assoc, ← key]
  congr 1
  have := congrArg (fun φ ↦ φ.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  exact this.symm

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

omit [NeZero N] in
lemma zetaHom_map [NeZero N] (k : ZMod N) :
    ρ ((Additive.toMul (zetaHom N hζ k) : Kˣ) : K) = ((Additive.toMul (zetaHom N hζ' k) : K'ˣ) : K') := by
  rw [← ZMod.natCast_zmod_val k, zetaHom_natCast, zetaHom_natCast]
  simp [zetaUnit, map_pow]

include hgc in

theorem phiGm_betaGm :
    phiGm c N hζ ≫ betaGm g = betaConst g (ZN N) ≫ (smallEtalePushforward g).map (phiGm c' N hζ') := by
  apply ((constAdj Y).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  rw [← cancel_mono ((smallEtalePushforwardTerminalSectionsIso g).hom.app (Gm Y'))]
  rw [Category.assoc, Category.assoc]
  erw [(smallEtalePushforwardTerminalSectionsIso g).hom.naturality (phiGm c' N hζ')]
  conv_rhs => rw [← Category.assoc]
  erw [betaConst_unit]
  rw [← Adjunction.homEquiv_unit]
  ext k
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [constAdj_homEquiv_apply, constAdj_homEquiv_apply, tsIso_app]
  erw [phiGm_app_toSheafify, phiGm_app_toSheafify]
  apply Gm.unit_injective
  apply Units.ext
  rw [Gm.unit_map]
  erw [Gm.unit_betaGm]
  rw [Gm.unit_psiApp, Gm.unit_psiApp, Units.coe_map, Units.coe_map]
  have hh : ((PreservesTerminal.iso (smallEtaleBaseChange g)).inv.left ≫
      pullback.fst (⊤_ SmallEtaleSite Y).hom g) ≫ (⊤_ SmallEtaleSite Y).hom =
        (⊤_ SmallEtaleSite Y').hom ≫ g := by
    have hc := pullback.condition (f := (⊤_ SmallEtaleSite Y).hom) (g := g)
    rw [Category.assoc]
    erw [hc]
    have hw := MorphismProperty.Over.w (PreservesTerminal.iso (smallEtaleBaseChange g)).inv
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hw)
  have := toGamma_semilinear g c c' ρ hgc _ hh ((Additive.toMul (zetaHom N hζ k.down) : Kˣ) : K)
  change _ = toGamma c' (⊤_ SmallEtaleSite Y') ((Additive.toMul (zetaHom N hζ' k.down) : K'ˣ) : K')
  rw [← zetaHom_map ρ N hζ hζ', ← this, Scheme.Hom.comp_appTop]
  rfl

include hgc in

theorem phi_betaMu :
    phi c N hζ ≫ betaMu g N = betaConst g (ZN N) ≫ (smallEtalePushforward g).map (phi c' N hζ') := by
  rw [← cancel_mono ((smallEtalePushforward g).map (kernel.ι (N • 𝟙 (Gm Y')))), Category.assoc,
    betaMu_ι, ← Category.assoc, phi_comp_ι, Category.assoc, ← Functor.map_comp, phi_comp_ι]
  exact phiGm_betaGm g c c' ρ hgc N hζ hζ'

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
/-- The adjoint of the pullback of μ_n is an isomorphism -/
theorem _root_.solution {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    IsIso (flat f (betaMu f n)) := by
  let c' := f ≫ c
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hc : f ≫ c = c' ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id]
  have hphi := phi_betaMu f c c' (RingHom.id k) hc n hζ hζ
  have h := flat_naturality f (phi c n hζ) (phi c' n hζ)
    (betaConst f (ZN n)) (betaMu f n) hphi
  rw [show flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom from
    (adjG f).homEquiv _ _ |>.symm_apply_apply _] at h
  have : IsIso ((smallEtalePullback f).map (phi c n hζ) ≫ flat f (betaMu f n)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left ((smallEtalePullback f).map (phi c n hζ)) _

end WeilConjectures.PoincareDuality.TraceFK
end

end
