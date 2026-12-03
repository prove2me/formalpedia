-- Prove2me | solution 1 for GlobalTheory.KeyOriginEnlarge.enlarge_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T01:25:10.801039+00:00
-- url     : https://prove2.me/submissions/41928318-ba2f-4884-8362-7d8b6c1530b9

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_24.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittingDatumBaseChangeLocalEnlargementStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingModTEmbedsStrictHenselianStatement
import Definitions.hex_9d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnlargeStrictHenselisationRetractMod
import Theorems.hex_f9.hex_bb.Thm_GlobalTheory_KeyOriginRetract_mem_originIdeal
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_KeyOriginRetract_sub_coeff_zero_mem
import Theorems.hex_08.hex_3c.Thm_GlobalTheory_KeyOriginRetract_map_mem_max_iff
import Theorems.hex_4d.hex_f5.Thm_GlobalTheory_KeyOriginRetract_ker_eq_bot_of_section
import Theorems.hex_18.hex_7c.Thm_GlobalTheory_NCyc_StrictLocLift_lift
import Theorems.hex_15.hex_f9.Thm_GlobalTheory_T_fittingDatum_baseChange_localEnlargement
import Theorems.hex_84.hex_83.Thm_GlobalTheory_T_localRing_mod_t_embeds_strictHenselian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginEnlarge
open GlobalTheory.KeyOriginRetract
namespace GlobalTheory.KeyOriginEnlarge
theorem _root_.solution : ∀ (T O : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing O] [IsLocalRing O] [Algebra T O]
    [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O], GlobalTheory.LocAcyc.AbsIntClosed T →
    ∀ (P : Ideal (Polynomial T)) [P.IsPrime] (φ : Localization.AtPrime P →+* O),
    φ.comp (algebraMap (Polynomial T) _) = algebraMap (Polynomial T) O →
    GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation φ → P = GlobalTheory.KeyOriginCut.originIdeal T →
    ∀ (q : ℕ), 0 < q → IsUnit (q : T) →
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A]
      [Algebra.EssFiniteType ℤ A] (i : A →+* T)
      (EA : Type) [CommRing EA] [Algebra (Polynomial A) EA] [Algebra A EA]
      [IsScalarTower A (Polynomial A) EA] [Algebra.Etale (Polynomial A) EA]
      (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
      (ψA : GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA) →+* GlobalTheory.LocAcyc.GenFib T O)
      (DA : Type) [CommRing DA] [Algebra (GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA)) DA]
      (actA : Multiplicative (ZMod q) →* (DA ≃ₐ[GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA)] DA)),
    GlobalTheory.KeyOriginEnlarge.Fits T O q A i EA QA jA ψA DA actA →
    ∃ (A' : Type) (_ : CommRing A') (_ : IsDomain A') (_ : IsLocalRing A') (_ : IsNoetherianRing A')
      (_ : IsIntegrallyClosed A') (_ : Algebra.EssFiniteType ℤ A') (i' : A' →+* T)
      (EA' : Type) (_ : CommRing EA') (_ : Algebra (Polynomial A') EA') (_ : Algebra A' EA')
      (_ : IsScalarTower A' (Polynomial A') EA') (_ : Algebra.Etale (Polynomial A') EA')
      (QA' : Ideal EA') (_ : QA'.IsPrime) (jA' : Localization.AtPrime QA' →+* O)
      (ψA' : GlobalTheory.LocAcyc.GenFib A' (Localization.AtPrime QA') →+* GlobalTheory.LocAcyc.GenFib T O)
      (DA' : Type) (_ : CommRing DA') (_ : Algebra (GlobalTheory.LocAcyc.GenFib A' (Localization.AtPrime QA')) DA')
      (actA' : Multiplicative (ZMod q) →* (DA' ≃ₐ[GlobalTheory.LocAcyc.GenFib A' (Localization.AtPrime QA')] DA')),
      GlobalTheory.KeyOriginEnlarge.Fits T O q A' i' EA' QA' jA' ψA' DA' actA' ∧
      (∃ ρ' : Localization.AtPrime QA' →+* A',
        GlobalTheory.KeyOriginEnlarge.Retracts T O A' i' EA' QA' jA' ρ' ∧ True) ∧
      ∃ (β : GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA) →+* GlobalTheory.LocAcyc.GenFib A' (Localization.AtPrime QA')) (h : DA →+* DA'),
        ψA'.comp β = ψA ∧
        h.comp (algebraMap (GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA)) DA) = (algebraMap (GlobalTheory.LocAcyc.GenFib A' (Localization.AtPrime QA')) DA').comp β := by
  intro T O _ _ _ _ _ _ _ _ hT P _ φ hφ hsh hP q hq0 hqT A _ _ _ _ _ _ i EA _ _ _ _ _ QA _ jA ψA DA _ _ actA hF
  have hF0 := hF
  obtain ⟨hi, hil, hqA, hQA, hjA, hψA, htor⟩ := hF
  haveI : HenselianLocalRing O := hsh.1
  haveI : IsLocalHom φ := hsh.2.2.1
  have hPmax : ∀ p : Polynomial T, algebraMap (Polynomial T) O p ∈ maximalIdeal O ↔ p ∈ P := by
    intro p
    rw [← hφ, RingHom.comp_apply, map_mem_max_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P p]
  have hTO : IsLocalHom (algebraMap T O) := by
    refine ⟨fun t ht => ?_⟩
    by_contra hu
    have hm : Polynomial.C t ∈ P := by
      rw [hP, mem_originIdeal]; simpa using hu
    rw [IsScalarTower.algebraMap_apply T (Polynomial T) O, Polynomial.algebraMap_eq] at ht
    exact (mem_maximalIdeal _).1 ((hPmax _).2 hm) ht
  haveI := hTO
  have hX : algebraMap (Polynomial T) O Polynomial.X ∈ maximalIdeal O :=
    (hPmax _).2 (by rw [hP, mem_originIdeal]; simp)
  let I : Ideal O := Ideal.span {algebraMap (Polynomial T) O Polynomial.X}
  have hIm : I ≤ maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).2 hX
  have hj : (jA.comp (algebraMap EA (Localization.AtPrime QA))).comp (algebraMap (Polynomial A) EA) =
      (algebraMap (Polynomial T) O).comp (Polynomial.mapRingHom i) := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hjA]
  obtain ⟨A₁, _, _, _, _, _, _, f, i₁, e, hi₁, hil₁, hfi, he, hag⟩ :=
    GlobalTheory.T.localRing_mod_t_embeds_strictHenselian T O hT hTO hX A i hi hil EA (jA.comp (algebraMap EA (Localization.AtPrime QA))) hj
  obtain ⟨EA', _, _, _, _, _, QA', _, jA', ψA', DA', _, _, actA', hF', ⟨β, h, hβ, hh⟩, γ, hγ, hjγ, hQ',
    hex, huniq⟩ := GlobalTheory.T.fittingDatum_baseChange_localEnlargement T O hT P φ hφ hsh hP q hq0 hqT A i EA QA jA ψA DA actA hF0 A₁ f i₁ hi₁ hil₁ hfi
  haveI := hil₁
  obtain ⟨σ, hσC, hσγ⟩ := hex A₁ (Polynomial.evalRingHom 0) e (by
    rw [he]
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map])
  have hag' : (Ideal.Quotient.mk I).comp ((algebraMap T O).comp (i₁.comp σ)) =
      (Ideal.Quotient.mk I).comp (jA'.comp (algebraMap EA' (Localization.AtPrime QA'))) := by
    apply huniq (O ⧸ I)
    · refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply σ, hσC, ← IsScalarTower.algebraMap_apply,
        ← RingHom.comp_apply jA', hF'.2.2.2.2.1, Ideal.Quotient.eq]
      have := sub_coeff_zero_mem (B := O) (p.map i₁)
      rw [Polynomial.coeff_map] at this
      rw [← neg_mem_iff, neg_sub]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using this
    · refine RingHom.ext fun x => ?_
      have h1 := RingHom.congr_fun hjγ x
      simp only [RingHom.comp_apply] at h1 ⊢
      rw [← RingHom.comp_apply σ γ, hσγ, h1, Ideal.Quotient.eq]
      exact hag x

  have hdiff : ∀ y : EA', algebraMap T O (i₁ (σ y)) - jA' (algebraMap EA' (Localization.AtPrime QA') y) ∈ I := by
    intro y
    have := RingHom.congr_fun hag' y
    simp only [RingHom.comp_apply] at this
    exact Ideal.Quotient.eq.1 this
  have hQc : ∀ y : EA', y ∈ QA' ↔ σ y ∈ maximalIdeal A₁ := by
    intro y
    rw [← map_mem_max_iff i₁, ← map_mem_max_iff (algebraMap T O)]
    conv_lhs => rw [hQ', Ideal.mem_comap, RingHom.comp_apply]
    have hd := hIm (hdiff y)
    constructor
    · intro hy; simpa using Ideal.add_mem _ hd hy
    · intro hy; simpa using Ideal.sub_mem _ hy hd
  have hunit : ∀ y : QA'.primeCompl, IsUnit (σ y) := by
    intro y
    by_contra hu
    exact y.2 ((hQc y).2 ((mem_maximalIdeal _).2 hu))
  let ρ' : Localization.AtPrime QA' →+* A₁ := IsLocalization.lift (M := QA'.primeCompl) hunit
  have hρσ : ρ'.comp (algebraMap EA' (Localization.AtPrime QA')) = σ := IsLocalization.lift_comp hunit
  have hρA : ρ'.comp (algebraMap A₁ (Localization.AtPrime QA')) = RingHom.id A₁ := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsScalarTower.algebraMap_apply A₁ EA' (Localization.AtPrime QA'), ← RingHom.comp_apply ρ', hρσ,
      IsScalarTower.algebraMap_apply A₁ (Polynomial A₁) EA', ← RingHom.comp_apply σ, hσC]
    simp
  have hρP : ∀ p : Polynomial A₁, ρ' (algebraMap (Polynomial A₁) (Localization.AtPrime QA') p) = p.coeff 0 := by
    intro p
    rw [IsScalarTower.algebraMap_apply (Polynomial A₁) EA' (Localization.AtPrime QA'), ← RingHom.comp_apply ρ', hρσ,
      ← RingHom.comp_apply σ, hσC]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hagR : (Ideal.Quotient.mk I).comp ((algebraMap T O).comp (i₁.comp ρ')) = (Ideal.Quotient.mk I).comp jA' := by
    refine IsLocalization.ringHom_ext QA'.primeCompl (RingHom.ext fun y => ?_)
    have h1 := RingHom.congr_fun hag' y
    simp only [RingHom.comp_apply] at h1 ⊢
    rw [← RingHom.comp_apply ρ' (algebraMap EA' (Localization.AtPrime QA')), hρσ]
    exact h1
  have hmod : ∀ x : Localization.AtPrime QA', algebraMap T O (i₁ (ρ' x)) - jA' x ∈ I := by
    intro x
    have := RingHom.congr_fun hagR x
    simp only [RingHom.comp_apply] at this
    exact Ideal.Quotient.eq.1 this

  let J : Ideal (Localization.AtPrime QA') := Ideal.span {algebraMap (Polynomial A₁) (Localization.AtPrime QA') Polynomial.X}
  have hJle : J ≤ RingHom.ker ρ' := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hρP]; simp
  have hJne : J ≠ ⊤ := by
    intro hJ
    have h1 : (1 : Localization.AtPrime QA') ∈ RingHom.ker ρ' := hJle (hJ ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  haveI : Nontrivial (Localization.AtPrime QA' ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJne
  haveI : IsLocalRing (Localization.AtPrime QA' ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  haveI : IsNoetherianRing EA' := Algebra.FiniteType.isNoetherianRing (Polynomial A₁) EA'
  haveI : IsNoetherianRing (Localization.AtPrime QA') :=
    IsLocalization.isNoetherianRing QA'.primeCompl _ inferInstance
  haveI : Algebra.FormallyUnramified EA' (Localization.AtPrime QA') :=
    Algebra.FormallyUnramified.of_isLocalization QA'.primeCompl
  haveI : Algebra.FormallyUnramified (Polynomial A₁) (Localization.AtPrime QA') :=
    Algebra.FormallyUnramified.comp _ EA' _
  haveI : Algebra.FormallyUnramified (Polynomial A₁) (Localization.AtPrime QA' ⧸ J) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ (Polynomial A₁) J) Ideal.Quotient.mk_surjective
  letI : Algebra (Polynomial A₁) A₁ := (Polynomial.evalRingHom 0).toAlgebra
  haveI : IsScalarTower A₁ (Polynomial A₁) (Localization.AtPrime QA') :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A₁ EA' (Localization.AtPrime QA'),
        IsScalarTower.algebraMap_apply A₁ (Polynomial A₁) EA', ← IsScalarTower.algebraMap_apply]
  have hρc : ∀ p : Polynomial A₁, ρ' (algebraMap (Polynomial A₁) (Localization.AtPrime QA') p) =
      algebraMap (Polynomial A₁) A₁ p := by
    intro p
    change ρ' _ = Polynomial.eval 0 p
    rw [hρP, Polynomial.coeff_zero_eq_eval_zero]
  let ρa : Localization.AtPrime QA' →ₐ[Polynomial A₁] A₁ := AlgHom.mk ρ' hρc
  let ρb : (Localization.AtPrime QA' ⧸ J) →ₐ[Polynomial A₁] A₁ :=
    Ideal.Quotient.liftₐ J ρa (fun a ha => hJle ha)
  have hιc : ∀ p : Polynomial A₁, ((Ideal.Quotient.mk J).comp (algebraMap A₁ (Localization.AtPrime QA')))
      (algebraMap (Polynomial A₁) A₁ p) = algebraMap (Polynomial A₁) (Localization.AtPrime QA' ⧸ J) p := by
    intro p
    change Ideal.Quotient.mk J (algebraMap A₁ (Localization.AtPrime QA') (Polynomial.eval 0 p)) =
      Ideal.Quotient.mk J (algebraMap (Polynomial A₁) (Localization.AtPrime QA') p)
    rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub, ← Polynomial.coeff_zero_eq_eval_zero]
    exact sub_coeff_zero_mem p
  let ιb : A₁ →ₐ[Polynomial A₁] (Localization.AtPrime QA' ⧸ J) :=
    AlgHom.mk ((Ideal.Quotient.mk J).comp (algebraMap A₁ (Localization.AtPrime QA'))) hιc
  have hcomp : ρb.comp ιb = AlgHom.id (Polynomial A₁) A₁ := by
    refine AlgHom.ext fun a => ?_
    exact RingHom.congr_fun hρA a
  have hkb := ker_eq_bot_of_section (Polynomial A₁) (Localization.AtPrime QA' ⧸ J) A₁ ρb ιb hcomp
  have hker : RingHom.ker ρ' = J := by
    refine le_antisymm (fun x hx => ?_) hJle
    have h1 : Ideal.Quotient.mk J x ∈ RingHom.ker ρb := hx
    rw [hkb, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  exact ⟨A₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₁,
    EA', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QA', inferInstance, jA', ψA',
    DA', inferInstance, inferInstance, actA', hF', ⟨ρ', ⟨hρA, hker, hmod⟩, trivial⟩, β, h, hβ, hh⟩
end GlobalTheory.KeyOriginEnlarge
