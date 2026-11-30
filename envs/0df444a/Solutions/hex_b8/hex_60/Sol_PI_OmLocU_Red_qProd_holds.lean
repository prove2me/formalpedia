-- Prove2me | solution 1 for PI.OmLocU.Red.qProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:47.583152+00:00
-- url     : https://prove2.me/submissions/6dcd67e4-9b09-4fa1-b964-7ac611a4a6ec

import Mathlib
import Definitions.hex_68.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IdemCases
import Definitions.hex_6b.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_QSplitHolds
import Theorems.hex_2b.hex_ab.Thm_PI_OmLocU_Red_card_QE
import Theorems.hex_11.hex_fd.Thm_PI_OmLocU_Red_bij_of_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
set_option linter.deprecated false
namespace PI.OmLocU.Red
theorem _root_.solution : QProd σ J ψ v := by
  intro hS hU hnp
  have hcm : IsCMExt F E σ := hS.1
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hI : IE (E := E) v ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v.ne_bot
  set ι := (UniqueFactorizationMonoid.factors (IE (E := E) v)).toFinset with hι
  have hmem : ∀ P : ι, (P : Ideal (𝓞 E)) ∈ UniqueFactorizationMonoid.factors (IE (E := E) v) :=
    fun P => Multiset.mem_toFinset.mp P.2
  have hprime : ∀ P : ι, (P : Ideal (𝓞 E)).IsPrime :=
    fun P => Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_factor _ (hmem P))
  have hne : ∀ P : ι, (P : Ideal (𝓞 E)) ≠ ⊥ :=
    fun P => (UniqueFactorizationMonoid.prime_of_factor _ (hmem P)).ne_zero
  have hle : ∀ P : ι, IE (E := E) v ≤ (P : Ideal (𝓞 E)) :=
    fun P => Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_factors (hmem P))
  have hcomap : ∀ P : ι,
      Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) (P : Ideal (𝓞 E)) = v.asIdeal := by
    intro P
    haveI := hprime P
    exact (v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top
      (Ideal.map_le_iff_le_comap.mp (hle P))).symm
  have hcount : ∀ P : ι, (P : Ideal (𝓞 E)) ^ Multiset.count (P : Ideal (𝓞 E))
      (UniqueFactorizationMonoid.factors (IE (E := E) v)) = P := by
    intro P
    haveI := hprime P
    haveI : (P : Ideal (𝓞 E)).LiesOver v.asIdeal := ⟨(hcomap P).symm⟩
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count v.asIdeal (P : Ideal (𝓞 E)) hI,
      hU P (hprime P) (hne P) (hcomap P), pow_one]
  let eqv : QE (E := E) v ≃+* ∀ P : ι, 𝓞 E ⧸ (P : Ideal (𝓞 E)) :=
    (IsDedekindDomain.quotientEquivPiFactors hI).trans
      (RingEquiv.piCongrRight fun P => Ideal.quotEquivOfEq (hcount P))
  have heqv : ∀ (y : 𝓞 E) (P : ι), eqv (Ideal.Quotient.mk _ y) P = Ideal.Quotient.mk _ y :=
    fun y P => rfl
  haveI hfinE : ∀ P : ι, Finite (𝓞 E ⧸ (P : Ideal (𝓞 E))) :=
    fun P => Ideal.finiteQuotientOfFreeOfNeBot _ (hne P)
  haveI : Finite (QE (E := E) v) := Finite.of_equiv _ eqv.symm.toEquiv
  have hinj : ∀ P : ι, Function.Injective (gP v (P : Ideal (𝓞 E)) (hle P)) := by
    intro P
    haveI := hprime P
    exact (gP v _ (hle P)).injective
  set q := Nat.card (𝓞 F ⧸ v.asIdeal) with hq
  have hq2 : 1 < q := Finite.one_lt_card
  have hcardP : ∀ P : ι, q ≤ Nat.card (𝓞 E ⧸ (P : Ideal (𝓞 E))) :=
    fun P => Nat.card_le_card_of_injective _ (hinj P)
  have hprod : ∏ P : ι, Nat.card (𝓞 E ⧸ (P : Ideal (𝓞 E))) = q ^ 2 := by
    rw [← Nat.card_pi, ← Nat.card_congr eqv.toEquiv, card_QE σ v hcm]
  have hn : Fintype.card ι = 2 := by
    have hpow : q ^ Fintype.card ι ≤ q ^ 2 := by
      rw [← hprod]
      calc q ^ Fintype.card ι = ∏ _P : ι, q := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod' fun P _ => hcardP P
    rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge
    · exfalso
      interval_cases hc : Fintype.card ι
      · haveI := Fintype.card_eq_zero_iff.mp hc
        rw [Finset.univ_eq_empty, Finset.prod_empty] at hprod
        nlinarith
      · obtain ⟨P0, hP0⟩ := Fintype.card_eq_one_iff.mp hc
        apply hnp
        haveI := hprime P0
        have h0 : ∀ z : 𝓞 E, z ∈ IE (E := E) v ↔
            Ideal.Quotient.mk (P0 : Ideal (𝓞 E)) z = 0 := by
          intro z
          rw [← Ideal.Quotient.eq_zero_iff_mem (I := IE (E := E) v)]
          constructor
          · intro hz
            have := congrArg (fun w => eqv w P0) hz
            simpa only [heqv, map_zero, Pi.zero_apply] using this
          · intro hz
            apply eqv.injective
            rw [map_zero]
            funext P
            obtain rfl := hP0 P
            rw [heqv, hz, Pi.zero_apply]
        rw [Ideal.isPrime_iff]
        refine ⟨fun h => (hprime P0).ne_top (top_le_iff.mp (h ▸ hle P0)), ?_⟩
        intro x y hxy
        rw [h0, map_mul] at hxy
        rw [h0, h0]
        exact mul_eq_zero.mp hxy
    · by_contra hne2
      have h3 : 3 ≤ Fintype.card ι := by omega
      have h4 : q ^ 3 ≤ q ^ Fintype.card ι := Nat.pow_le_pow_right (by omega) h3
      have h5 : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq2 (by norm_num)
      linarith
  let eι := Fintype.equivFinOfCardEq hn
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hall : ∀ P : ι, P = eι.symm 0 ∨ P = eι.symm 1 := by
    intro P
    rcases hfin2 (eι P) with h | h
    · left; rw [← h, Equiv.symm_apply_apply]
    · right; rw [← h, Equiv.symm_apply_apply]
  have hprod2 : Nat.card (𝓞 E ⧸ ((eι.symm 0 : ι) : Ideal (𝓞 E))) *
      Nat.card (𝓞 E ⧸ ((eι.symm 1 : ι) : Ideal (𝓞 E))) = q ^ 2 := by
    rw [← hprod, ← eι.symm.prod_comp, Fin.prod_univ_two]
  have hc0 := hcardP (eι.symm 0)
  have hc1 := hcardP (eι.symm 1)
  have hcq : ∀ P : ι, Nat.card (𝓞 E ⧸ (P : Ideal (𝓞 E))) = q := by
    intro P
    rcases hall P with rfl | rfl
    · nlinarith
    · nlinarith
  let eP : ∀ P : ι, (𝓞 F ⧸ v.asIdeal) ≃+* 𝓞 E ⧸ (P : Ideal (𝓞 E)) := fun P =>
    RingEquiv.ofBijective (gP v _ (hle P)) (bij_of_card _ (hinj P) (hcq P).symm)
  let φ : QE (E := E) v →+* (𝓞 F ⧸ v.asIdeal) × (𝓞 F ⧸ v.asIdeal) :=
    RingHom.prod
      (((eP (eι.symm 0)).symm : _ →+* _).comp
        ((Pi.evalRingHom (fun P : ι => 𝓞 E ⧸ (P : Ideal (𝓞 E))) (eι.symm 0)).comp
          (eqv : QE (E := E) v →+* _)))
      (((eP (eι.symm 1)).symm : _ →+* _).comp
        ((Pi.evalRingHom (fun P : ι => 𝓞 E ⧸ (P : Ideal (𝓞 E))) (eι.symm 1)).comp
          (eqv : QE (E := E) v →+* _)))
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h0 : eqv a (eι.symm 0) = eqv b (eι.symm 0) :=
      (eP (eι.symm 0)).symm.injective (congrArg Prod.fst hab)
    have h1 : eqv a (eι.symm 1) = eqv b (eι.symm 1) :=
      (eP (eι.symm 1)).symm.injective (congrArg Prod.snd hab)
    apply eqv.injective
    funext P
    rcases hall P with rfl | rfl
    · exact h0
    · exact h1
  have hbij : Function.Bijective φ :=
    bij_of_card φ hφinj (by rw [Nat.card_prod, card_QE σ v hcm, sq])
  refine ⟨RingEquiv.ofBijective φ hbij, fun c => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 := Ideal.Quotient.algebraMap_quotient_map_quotient (S := 𝓞 E) (p := v.asIdeal) f
  rw [RingEquiv.ofBijective_apply]
  refine Prod.ext ?_ ?_
  · show (eP (eι.symm 0)).symm (eqv (algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v)
      (Ideal.Quotient.mk v.asIdeal f)) (eι.symm 0)) = _
    rw [RingEquiv.symm_apply_eq]
    rw [show algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) (Ideal.Quotient.mk v.asIdeal f) =
      Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) f) from h1, heqv]
    rfl
  · show (eP (eι.symm 1)).symm (eqv (algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v)
      (Ideal.Quotient.mk v.asIdeal f)) (eι.symm 1)) = _
    rw [RingEquiv.symm_apply_eq]
    rw [show algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) (Ideal.Quotient.mk v.asIdeal f) =
      Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) f) from h1, heqv]
    rfl
end PI.OmLocU.Red
