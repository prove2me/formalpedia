-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_props
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:16:16.666041+00:00
-- url     : https://prove2.me/submissions/8cbaaddc-7d57-46ae-80f9-f2d38b36d1bd

import Definitions.hex_21.hex_f1.Def_HodgeComputerFormal_CechDeRham_Support2b

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section SupportPropsProof

variable {K : Type u} [CommRing K]

theorem H_dR_pullback_bijective_of_support_vanish {X U : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (h0 : Subsingleton (H_dR_support hj hX hU n))
    (h1 : Subsingleton (H_dR_support hj hX hU (n + 1))) :
    Function.Bijective (H_dR_pullback hj hU hX n) := by
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  rw [H_dR_pullback_eq_pullbackChainMap hj hU hX hex.choose CovX₀
      hex.choose_spec.choose hex.choose_spec.choose_spec n]
  have hbij : Function.Bijective
      ((pullbackChainMap hj hex.choose CovX₀ hex.choose_spec.choose
        hex.choose_spec.choose_spec).mapH n) :=
    KComplex.mapH_bijective_of_fib_vanish _ n h0 h1
  exact (H_dR_equiv sU hU hex.choose n).bijective.comp
    (hbij.comp (H_dR_equiv sX hX CovX₀ n).symm.bijective)

theorem H_dR_support_restrict_bijective {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (h0 : Subsingleton (H_dR_support hjU hX hU n))
    (h1 : Subsingleton (H_dR_support hjU hX hU (n + 1))) :
    Function.Bijective (H_dR_support_restrict hjU hjW hX hU hW n) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  let e1 := H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
    CovX CovW (ρU ∘ ρW) hρWU n
  let e2 := H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n
  let fComp := supportRestrictChainMap hjU hjW CovX CovU CovW ρU hρU ρW hρW
  have h0' : Subsingleton ((supportComplex hjU CovX CovU ρU hρU).H n) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU n).toEquiv h0
  have h1' : Subsingleton ((supportComplex hjU CovX CovU ρU hρU).H (n + 1)) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU (n + 1)).toEquiv h1
  have hcomp := pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU
  have hbij := KComplex.fibCompMap_bijective_of_fib_vanish
    (pullbackChainMap hjU CovU CovX ρU hρU) (pullbackChainMap hjW CovW CovU ρW hρW) n h0' h1'
  have hbij' : Function.Bijective (fComp.mapH n) := by
    have haux : ∀ (φ : KChainMap (cechDeRhamComplex sX CovX) (cechDeRhamComplex sW CovW))
        (hφ : (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) = φ)
        (hsq : (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) =
          (KChainMap.id (cechDeRhamComplex sW CovW)).comp φ),
        Function.Bijective ((KComplex.fibMap (φ₁ := φ) (φ₂ := pullbackChainMap hjW CovW CovU ρW hρW)
          (pullbackChainMap hjU CovU CovX ρU hρU) (KChainMap.id (cechDeRhamComplex sW CovW)) hsq).mapH n) := by
      intro φ hφ hsq; subst hφ; exact hbij
    exact haux _ hcomp _
  change Function.Bijective (e2.toLinearMap ∘ₗ fComp.mapH n ∘ₗ e1.symm.toLinearMap)
  exact e2.bijective.comp (hbij'.comp e1.symm.bijective)

/-- **Closed-Triple Stratification Vanishing:** If `H^n_{X \ U}(X) = 0` and `H^n_{U \ W}(U) = 0`,
then `H^n_{X \ W}(X) = 0`! -/
theorem H_dR_support_vanish_of_strat {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hXU : Subsingleton (H_dR_support hjU hX hU n))
    (hUW : Subsingleton (H_dR_support hjW hU hW n)) :
    Subsingleton (H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  have hXU' : Subsingleton ((supportComplex hjU CovX CovU ρU hρU).H n) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU n).toEquiv hXU
  have hUW' : Subsingleton ((supportComplex hjW CovU CovW ρW hρW).H n) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n).toEquiv hUW
  have hcomp := pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU
  have hsub := KComplex.fib_comp_vanish_of_vanish
    (pullbackChainMap hjU CovU CovX ρU hρU) (pullbackChainMap hjW CovW CovU ρW hρW) n hXU' hUW'
  have hsub' : Subsingleton
      ((supportComplex (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovX CovW (ρU ∘ ρW) hρWU).H n) := by
    have haux : ∀ (φ : KChainMap (cechDeRhamComplex sX CovX) (cechDeRhamComplex sW CovW)),
        (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) = φ →
        Subsingleton ((KComplex.fib φ).H n) := by
      intro φ hφ; subst hφ; exact hsub
    exact haux _ hcomp
  exact @Equiv.subsingleton _ _
    (H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
      CovX CovW (ρU ∘ ρW) hρWU n).symm.toEquiv hsub'

/-- Reverse closed-triple vanishing: if `H^n_{X \ W}(X) = 0` and `H^{n-1}_{U \ W}(U) = 0`,
then `H^n_{X \ U}(X) = 0`! -/
theorem H_dR_support_vanish_left_of_strat {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hXW : Subsingleton (H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n))
    (hUW : Subsingleton (H_dR_support hjW hU hW (n - 1))) :
    Subsingleton (H_dR_support hjU hX hU n) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  have hXW' : Subsingleton
      ((supportComplex (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovX CovW (ρU ∘ ρW) hρWU).H n) :=
    @Equiv.subsingleton _ _
      (H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
        CovX CovW (ρU ∘ ρW) hρWU n).toEquiv hXW
  have hUW' : Subsingleton ((supportComplex hjW CovU CovW ρW hρW).H (n - 1)) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjW hU hW CovU CovW ρW hρW (n - 1)).toEquiv hUW
  have hcomp := pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU
  have hXW'' : Subsingleton
      ((KComplex.fib ((pullbackChainMap hjW CovW CovU ρW hρW).comp
        (pullbackChainMap hjU CovU CovX ρU hρU))).H n) := by
    have haux : ∀ (φ : KChainMap (cechDeRhamComplex sX CovX) (cechDeRhamComplex sW CovW)),
        (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) = φ →
        Subsingleton ((KComplex.fib φ).H n) →
        Subsingleton ((KComplex.fib ((pullbackChainMap hjW CovW CovU ρW hρW).comp
          (pullbackChainMap hjU CovU CovX ρU hρU))).H n) := by
      intro φ hφ hs; subst hφ; exact hs
    exact haux _ hcomp hXW'
  have hsub := KComplex.fib_vanish_of_comp_and_right
    (pullbackChainMap hjU CovU CovX ρU hρU) (pullbackChainMap hjW CovW CovU ρW hρW) n hXW'' hUW'
  exact @Equiv.subsingleton _ _
    (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU n).symm.toEquiv hsub

private lemma fib_subsingleton_of_isQuasiIso {A B : KComplex.{u, u} K}
    (φ : KChainMap A B) (hqis : φ.IsQuasiIso) (n : ℤ) :
    Subsingleton ((KComplex.fib φ).H n) := by
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  set z := x - y
  have hproj0 : (KComplex.fibProj φ).mapH n z = 0 :=
    (hqis n).1 (by
      rw [map_zero]
      exact (KComplex.fib_exact_at_A φ n _).mpr ⟨z, rfl⟩)
  obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib φ n z).mp hproj0
  obtain ⟨a, ha⟩ := (hqis (n - 1)).2 b
  rw [← hb]
  exact (KComplex.fib_exact_at_B φ n b).mpr ⟨a, ha⟩

/-- **Iso Invariance:** If `j : U ⟶ X` is an isomorphism (e.g. `U = ⊤`), then
`H_dR_support hj hX hU n` vanishes in every degree `n`! -/
theorem H_dR_support_vanish_of_isIso {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} [IsIso j] (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    Subsingleton (H_dR_support hj hX hU n) := by
  let CovX := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX
  let φ := pullbackChainMap hj hex.choose CovX hex.choose_spec.choose hex.choose_spec.choose_spec
  have hinv : inv j ≫ sU = sX := by
    rw [← hj, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hqis : φ.IsQuasiIso := by
    intro d
    have hbi : Function.Bijective (H_dR_pullback hj hU hX d) := by
      refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hX hU d) fun x => ?_,
        Function.RightInverse.surjective (g := H_dR_pullback hinv hX hU d) fun y => ?_⟩
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have hcomp : inv j ≫ j = 𝟙 X := IsIso.inv_hom_id j
        have haux : ∀ (g : X ⟶ X) (hg : g = 𝟙 X) (hgs : g ≫ sX = sX),
            H_dR_pullback hgs hX hX d x = x := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (inv j ≫ j) hcomp _
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have hcomp : j ≫ inv j = 𝟙 U := IsIso.hom_inv_id j
        have haux : ∀ (g : U ⟶ U) (hg : g = 𝟙 U) (hgs : g ≫ sU = sU),
            H_dR_pullback hgs hU hU d y = y := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (j ≫ inv j) hcomp _
    rw [H_dR_pullback_eq_pullbackChainMap hj hU hX hex.choose CovX
        hex.choose_spec.choose hex.choose_spec.choose_spec d] at hbi
    have h1 := (Function.Bijective.of_comp_iff' (H_dR_equiv sU hU hex.choose d).bijective _).mp hbi
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sX hX CovX d).symm.bijective).mp h1
  exact fib_subsingleton_of_isQuasiIso φ hqis n

end SupportPropsProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.SupportPropsBundle.{u} where
  H_dR_pullback_bijective_of_support_vanish := fun {_} _ {_ _} _ _ {_ _ _} hj hX hU n h0 h1 =>
    HodgeComputer.CechDeRham.H_dR_pullback_bijective_of_support_vanish hj hX hU n h0 h1
  H_dR_support_restrict_bijective := fun {_} _ {_ _ _} _ _ _ {_ _ _ _ _} hj hi hX hU hW n h0 h1 =>
    HodgeComputer.CechDeRham.H_dR_support_restrict_bijective hj hi hX hU hW n h0 h1
  H_dR_support_vanish_of_strat := fun {_} _ {_ _ _} _ _ _ {_ _ _ _ _} hj hi hX hU hW n h0 h1 =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_of_strat hj hi hX hU hW n h0 h1
  H_dR_support_vanish_left_of_strat := fun {_} _ {_ _ _} _ _ _ {_ _ _ _ _} hj hi hX hU hW n h0 h1 =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_left_of_strat hj hi hX hU hW n h0 h1
  H_dR_support_vanish_of_isIso := fun {_} _ {_ _} _ _ {_ _ _} _ hj hX hU n =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_of_isIso hj hX hU n
