-- Prove2me | solution 1 for GlobalTheory.KeyOriginTransport.etale_closure_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:25:47.541329+00:00
-- url     : https://prove2.me/submissions/5040089e-6d72-415d-ad06-36f31d936336

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
import Theorems.hex_33.hex_52.Thm_P2M_GlobalTheory_KeyOriginTransport_equiv__tmul_one_822383969feb
import Theorems.hex_98.hex_c8.Thm_P2M_GlobalTheory_KeyOriginTransport_equiv__symm_tmul_one_42fbef2bc9a0
import Theorems.hex_34.hex_1f.Thm_GlobalTheory_KeyOriginTransport_isUnit_tmul_one
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_KeyOriginBC_isZTorsor_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginTransport
theorem _root_.solution
    (H : ∀ (S S₁ K K₁ : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [CommRing S₁]
      [IsDomain S₁] [IsDiscreteValuationRing S₁] [Field K] [Algebra S K] [IsFractionRing S K] [Field K₁]
      [Algebra S₁ K₁] [IsFractionRing S₁ K₁] [Algebra S S₁] [Algebra K K₁] [Algebra S K₁]
      [IsScalarTower S K K₁] [IsScalarTower S S₁ K₁],
      Function.Injective (algebraMap S S₁) → ∀ (q : ℕ), 0 < q → IsUnit (q : S) →
      ∀ π : S, Irreducible π → ∀ y : S₁, y ^ q = algebraMap S S₁ π →
      ∀ (M : Type) [CommRing M] [Algebra K M] (act : Multiplicative (ZMod q) →* (M ≃ₐ[K] M)),
      GlobalTheory.KeyOriginCut.IsZTorsor K M q act →
      Algebra.Etale S₁ (integralClosure S₁ (K₁ ⊗[K] M)))
    (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
    (hAR : Function.Injective (algebraMap A R))
    (A₁ R₁ : Type) [CommRing A₁] [IsDomain A₁] [CommRing R₁] [IsDomain R₁] [Algebra A₁ R₁]
    (hAR₁ : Function.Injective (algebraMap A₁ R₁)) (φ : R →+* R₁)
    (β : GlobalTheory.LocAcyc.GenFib A R →+* GlobalTheory.LocAcyc.GenFib A₁ R₁)
    (hβ : β.comp (algebraMap R (GlobalTheory.LocAcyc.GenFib A R)) =
      (algebraMap R₁ (GlobalTheory.LocAcyc.GenFib A₁ R₁)).comp φ)
    (DA : Type) [CommRing DA] [Algebra (GlobalTheory.LocAcyc.GenFib A R) DA] (q : ℕ)
    (act : Multiplicative (ZMod q) →* (DA ≃ₐ[GlobalTheory.LocAcyc.GenFib A R] DA)) (hq : 0 < q)
    (htor : GlobalTheory.KeyOriginCut.IsZTorsor (GlobalTheory.LocAcyc.GenFib A R) DA q act)
    (S S₁ : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [CommRing S₁] [IsDomain S₁]
    [IsDiscreteValuationRing S₁] [Algebra R S] [Algebra R₁ S₁] [Algebra S S₁]
    (hRS : Function.Injective (algebraMap R S)) (hR₁S₁ : Function.Injective (algebraMap R₁ S₁))
    (hloc : ∀ r : R, algebraMap S S₁ (algebraMap R S r) = algebraMap R₁ S₁ (φ r))
    (hSS₁ : Function.Injective (algebraMap S S₁)) (hqS : IsUnit (q : S))
    (ϖ : S) (hϖ : Irreducible ϖ) (y : S₁) (hy : y ^ q = algebraMap S S₁ ϖ)
    (x : R₁) (hx0 : algebraMap R₁ S₁ x ≠ 0) (hxu : ¬ IsUnit (algebraMap R₁ S₁ x))
    (hxB : IsUnit (algebraMap R₁ (GlobalTheory.LocAcyc.GenFib A₁ R₁) x)) :
    letI := (GlobalTheory.KeyOriginNoeth.baseHom A₁ R₁ (BC β DA)).toAlgebra
    Algebra.Etale S₁ (integralClosure S₁ (S₁ ⊗[R₁] BC β DA)) := by
  haveI : FaithfulSMul S (FractionRing S₁) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 ?_
    rw [IsScalarTower.algebraMap_eq S S₁ (FractionRing S₁)]
    exact (IsFractionRing.injective S₁ (FractionRing S₁)).comp hSS₁
  letI algKK₁ : Algebra (FractionRing S) (FractionRing S₁) := FractionRing.liftAlgebra S (FractionRing S₁)
  haveI : IsScalarTower S (FractionRing S) (FractionRing S₁) := FractionRing.isScalarTower_liftAlgebra _ _
  let γ : GlobalTheory.LocAcyc.GenFib A R →+* FractionRing S :=
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid R (nonZeroDivisors A))
      (g := (algebraMap S (FractionRing S)).comp (algebraMap R S)) (by
      rintro ⟨_, a, ha, rfl⟩
      refine isUnit_iff_ne_zero.2 ?_
      simp only [RingHom.comp_apply]
      intro h
      have h1 := (injective_iff_map_eq_zero _).1 (IsFractionRing.injective S (FractionRing S)) _ h
      have h2 := (injective_iff_map_eq_zero _).1 hRS _ h1
      have h3 := (injective_iff_map_eq_zero _).1 hAR _ h2
      exact nonZeroDivisors.ne_zero ha h3)
  let ι : GlobalTheory.LocAcyc.GenFib A₁ R₁ →+* FractionRing S₁ :=
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid R₁ (nonZeroDivisors A₁))
      (g := (algebraMap S₁ (FractionRing S₁)).comp (algebraMap R₁ S₁)) (by
      rintro ⟨_, a, ha, rfl⟩
      refine isUnit_iff_ne_zero.2 ?_
      simp only [RingHom.comp_apply]
      intro h
      have h1 := (injective_iff_map_eq_zero _).1 (IsFractionRing.injective S₁ (FractionRing S₁)) _ h
      have h2 := (injective_iff_map_eq_zero _).1 hR₁S₁ _ h1
      have h3 := (injective_iff_map_eq_zero _).1 hAR₁ _ h2
      exact nonZeroDivisors.ne_zero ha h3)
  have hι : ι.comp (algebraMap R₁ (GlobalTheory.LocAcyc.GenFib A₁ R₁)) =
      (algebraMap S₁ (FractionRing S₁)).comp (algebraMap R₁ S₁) := IsLocalization.lift_comp _
  letI algBK₁ : Algebra (GlobalTheory.LocAcyc.GenFib A R) (FractionRing S₁) :=
    ((algebraMap (FractionRing S) (FractionRing S₁)).comp γ).toAlgebra
  have hBK₂ : algebraMap (GlobalTheory.LocAcyc.GenFib A R) (FractionRing S₁) =
      (algebraMap (FractionRing S) (FractionRing S₁)).comp γ := rfl
  have hBK₁ : algebraMap (GlobalTheory.LocAcyc.GenFib A R) (FractionRing S₁) = ι.comp β := by
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid R (nonZeroDivisors A))
    apply RingHom.ext; intro r
    rw [hBK₂, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      ← RingHom.comp_apply β, hβ, RingHom.comp_apply]
    have e1 : γ (algebraMap R (GlobalTheory.LocAcyc.GenFib A R) r) =
        algebraMap S (FractionRing S) (algebraMap R S r) := IsLocalization.lift_eq _ _
    have e2 : ι (algebraMap R₁ (GlobalTheory.LocAcyc.GenFib A₁ R₁) (φ r)) =
        algebraMap S₁ (FractionRing S₁) (algebraMap R₁ S₁ (φ r)) := IsLocalization.lift_eq _ _
    rw [e1, e2, ← IsScalarTower.algebraMap_apply S (FractionRing S) (FractionRing S₁),
      IsScalarTower.algebraMap_apply S S₁ (FractionRing S₁), hloc]
  letI algD : Algebra R₁ (BC β DA) := (GlobalTheory.KeyOriginNoeth.baseHom A₁ R₁ (BC β DA)).toAlgebra
  have hD : algebraMap R₁ (BC β DA) =
      (algebraMap (GlobalTheory.LocAcyc.GenFib A₁ R₁) (BC β DA)).comp (algebraMap R₁ (GlobalTheory.LocAcyc.GenFib A₁ R₁)) := rfl
  have hunit := isUnit_tmul_one (S₁ := S₁) β hD x hx0 hxu hxB
  let e₁ := equiv₁ β ι hBK₁ hD hι hunit (Algebra.algebraMapSubmonoid R₁ (nonZeroDivisors A₁))
  let e₂ := equiv₂ (K₁ := FractionRing S₁) (DA := DA) γ hBK₂
  let e : (S₁ ⊗[R₁] BC β DA) ≃ₐ[S₁] (FractionRing S₁ ⊗[FractionRing S] BC γ DA) :=
    AlgEquiv.ofRingEquiv (f := e₁.trans e₂.symm) (fun s => by
      rw [RingEquiv.trans_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, equiv₁_tmul_one, equiv₂_symm_tmul_one, Algebra.TensorProduct.algebraMap_apply])
  have hE := H S S₁ (FractionRing S) (FractionRing S₁) hSS₁ q hq hqS ϖ hϖ y hy
    (BC γ DA) (bcAct γ DA q act) (isZTorsor_bc γ DA q hq act htor)
  exact Algebra.Etale.of_equiv (AlgEquiv.mapIntegralClosure e.symm)
end GlobalTheory.KeyOriginTransport
