-- Prove2me | solution 1 for GlobalTheory.PrimeToInertia.exists_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:15.969181+00:00
-- url     : https://prove2.me/submissions/b3ca2b01-94a2-431d-bf82-2679d681c35d

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_PrimeToInertia_isUnit_sub_one_of_orderOf
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.PrimeToInertia
theorem _root_.solution (bkP : BKPh X) (i : X.Tw) (s : X.Sig i) (h : GalHyp bkP i s)
    (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∈ Spl (X := X) i) :
    ∃ σ ∈ Ine (F := D.host.E) (N.plOm.1 v), IsUnit (Tmat i s σ - 1).det := by
  obtain ⟨hv1, hv2⟩ := hv
  have hA := N.plOm.2 v
  by_cases hg : ∃ k, v ∈ placesOver D.host.E (D.host.g k)
  · obtain ⟨k, hk⟩ := hg
    obtain ⟨σ, hσ, hd⟩ := (h.2.1.2 k (fun e => hv2 (e ▸ hk)) v hk _ hA).2
    refine ⟨σ, hσ, ?_⟩
    have e : Tmat i s σ - 1 = (((chiS i s σ)⁻¹ : (X.O0 i)ˣ) : X.O0 i) •
        (((X.rhoS i s σ : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)) -
          ((chiS i s σ : (X.O0 i)ˣ) : X.O0 i) • 1) := by
      rw [smul_sub, smul_smul, Units.inv_mul, one_smul]; rfl
    rw [e, Matrix.det_smul]
    refine ((Units.isUnit _).pow _).mul ?_
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    convert hd using 2
    ext a b
    by_cases hab : a = b <;> simp [rbar, Matrix.one_apply, hab]
  · have hg' : ∀ k, v ∉ placesOver D.host.E (D.host.g k) := fun k hk => hg ⟨k, hk⟩
    have hp : v ∈ X.pD i := by
      rcases hv1 with h1 | h1
      · exact absurd (Set.mem_iUnion.1 h1) hg
      · exact h1
    have hl : (X.l i).Prime := Fact.out
    obtain ⟨q, hq, hq15, hql⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ 15 ∧ X.l i ≠ q := by
      by_cases h3 : X.l i = 3
      · exact ⟨5, by norm_num, by norm_num, by omega⟩
      · exact ⟨3, by norm_num, by norm_num, h3⟩
    have : Fact q.Prime := ⟨hq⟩
    have hc := X.delta_15 i v hp _ hA
    have : Finite ((Ine (F := D.host.E) (N.plOm.1 v)).map (X.delta i)) :=
      Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    obtain ⟨⟨_, σ, hσ, rfl⟩, hz⟩ := exists_prime_orderOf_dvd_card' q (hc ▸ hq15)
    rw [← Subgroup.orderOf_coe] at hz
    refine ⟨σ, hσ, ?_⟩
    have ho : orderOf (chiS i s σ)⁻¹ = q := by
      rw [orderOf_inv, chiS, X.twistCharacterFamily_at_auxiliaryPlaces i _ _ v hp _ hA σ hσ]
      split_ifs
      · exact hz
      · rw [orderOf_inv]; exact hz
    have hu := isUnit_sub_one_of_orderOf ((Nat.coprime_primes hl hq).2 hql) hq.one_lt (l_mem i) _ ho
    have e : Tmat i s σ - 1 = ((((chiS i s σ)⁻¹ : (X.O0 i)ˣ) : X.O0 i) - 1) • 1 := by
      rw [Tmat, h.1.1 v hv2 hg' _ hA σ hσ, sub_smul, one_smul]; rfl
    rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
    exact hu.pow _
end GlobalTheory.PrimeToInertia
