-- Prove2me | solution 1 for UpperTheory.HF.Formalism.HC.HostAx.splitsC_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:09:38.580845+00:00
-- url     : https://prove2.me/submissions/928cadf0-ddec-4b75-bb79-84e4d08b73fe

import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuDefs
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsRationalUnitaryDeterminantMap
import Definitions.hex_b3.hex_68.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuNotdvdmuWofunramified
import Definitions.hex_af.hex_e8.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuIsRteqoneofsubmem
import Definitions.hex_8c.hex_e4.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_splitComplete
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ac.hex_3d.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuSplitsCfacts
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_63.hex_29.Thm_Formalism_HC_HostAx_sqd_ne_zero
import Theorems.hex_bc.hex_2c.Thm_Formalism_HC_HostRaw_conj_ne_one
import Theorems.hex_1c.hex_8f.Thm_Formalism_HC_HostRaw_conj_sqd
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_64.hex_b4.Thm_Formalism_HC_HostRaw_w_pos
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_04.Thm_GlobalTheory_Mem_Chr_conjPl_iff_mem
import Theorems.hex_4b.hex_95.Thm_GlobalTheory_Mem_Chr_conjPl_iff_smul
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_c4.hex_f7.Thm_GlobalTheory_Mem_Chr_ncard_places_eq_primesOver
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_Mem_Chr_splitsC_place
import Theorems.hex_7a.hex_0b.Thm_GlobalTheory_Mem_Chr_under_eq_iff_under_ne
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
import Theorems.hex_6b.hex_29.Thm_UpperTheory_HF_Formalism_HC_HostAx_isRt_eq_one_of_sub_mem
import Theorems.hex_eb.hex_98.Thm_UpperTheory_HF_Formalism_HC_HostAx_not_dvd_muW_of_unramified
import Theorems.hex_ee.hex_24.Thm_UpperTheory_HF_Formalism_HC_HostRaw_isRt_iff_pow
import Theorems.hex_9e.hex_c9.Thm_UpperTheory_HF_split_complete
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
open UpperTheory.HF
open NumberField IsDedekindDomain Formalism.HC Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory
open scoped Pointwise
private theorem not_dvd_discr_of_splitsC {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (hs : SplitsC L p) : ¬ (p : ℤ) ∣ discr L := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (Ideal.span {(p : ℤ)}) (𝓞 L) (L ≃ₐ[ℚ] L)
  unfold SplitsC at hs
  rw [← ncard_places_eq_primesOver hp, hs, IsGalois.card_aut_eq_finrank] at h1
  have he := Nat.eq_one_of_mul_eq_one_right ((mul_eq_left₀ Module.finrank_pos.ne').1 h1)
  rw [NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hpZ,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hlo
  rwa [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (L ≃ₐ[ℚ] L)] at he
private theorem exists_place {L : Type} [Field L] [NumberField L] {p : ℕ} (hs : SplitsC L p) :
    ∃ v : HeightOneSpectrum (𝓞 L), ((p : ℕ) : 𝓞 L) ∈ v.asIdeal := by
  unfold SplitsC at hs
  exact Set.nonempty_of_ncard_ne_zero (hs ▸ Module.finrank_pos.ne')
private theorem pow_sub_one_mem {L : Type} [Field L] [NumberField L] {p : ℕ} (v : HeightOneSpectrum (𝓞 L))
    (hN : Ideal.absNorm v.asIdeal = p) {x : 𝓞 L} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1) :
    x ^ (p - 1) - 1 ∈ v.asIdeal := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 L ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let := Fintype.ofFinite (𝓞 L ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 L ⧸ v.asIdeal) = p := by
    rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have h0 : Ideal.Quotient.mk v.asIdeal x ≠ 0 := by
    intro h
    have h1 := congrArg (Ideal.Quotient.mk v.asIdeal) hx
    rw [map_pow, h, zero_pow hm, map_one] at h1
    exact zero_ne_one h1
  rw [← Ideal.Quotient.eq, map_pow, map_one, ← hc]
  exact FiniteField.pow_card_sub_one_eq_one _ h0
end

set_option autoImplicit false
open UpperTheory.HF
open NumberField IsDedekindDomain Formalism.HC Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory
open scoped Pointwise
namespace UpperTheory.HF.Formalism.HC.HostAx
theorem _root_.solution :
    ∀ {φ : Frame} (H : HostAx φ) (p : ℕ), p.Prime → (p ≡ 1 [MOD H.condN] → SplitsC H.E p) ∧
      (SplitsC H.E p → ¬ p ∣ H.w ∧ H.w ∣ p - 1 ∧ ∀ v : HeightOneSpectrum (𝓞 H.E), ((p : ℕ) : 𝓞 H.E) ∈ v.asIdeal →
        Ideal.absNorm v.asIdeal = p ∧ ((p : ℕ) : 𝓞 H.E) ∉ v.asIdeal ^ 2 ∧ ¬ ConjPl H.conj.toRingEquiv v v ∧
        (∃ x : 𝓞 H.E, x ∈ v.asIdeal ∧ ∀ y : 𝓞 H.E, (y : H.E) = H.conj (x : H.E) → y ∉ v.asIdeal) ∧
        ∀ Q : HeightOneSpectrum (𝓞 H.K), ((p : ℕ) : 𝓞 H.K) ∈ Q.asIdeal → ∀ v', ConjPl H.conj.toRingEquiv v v' →
          ((p : ℕ) : 𝓞 H.E) ∈ v'.asIdeal ∧ (v.under (𝓞 H.K) = Q ↔ v'.under (𝓞 H.K) ≠ Q)) := by
  intro φ H p hp
  have hG : IsGalois ℚ H.E := H.galois
  refine ⟨fun h => ?_, fun hs => ?_⟩
  · unfold SplitsC
    rw [ncard_places_eq_primesOver hp, (UpperTheory.HF.split_complete φ H p hp h).2.2.2.2.2, H.finrank_cmField]
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_dvd_discr_of_splitsC hp hs (by exact_mod_cast H.der.discr_primes.2.1)
  obtain ⟨v₀, hv₀⟩ := exists_place hs
  obtain ⟨hN₀, hu₀, -⟩ := splitsC_place hp hs v₀ hv₀
  have hpw : ¬ p ∣ H.w := H.not_dvd_muW_of_unramified p hp hp2 v₀.asIdeal v₀.isPrime hv₀ hu₀
  refine ⟨hpw, ?_, fun v hv => ?_⟩
  · have hζ := H.muGen_prim
    let x : 𝓞 H.E := hζ.toInteger
    have hx : (x : H.E) = H.muGen := rfl
    have hxw : x ^ H.w = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
    have h1 : x ^ (p - 1) = 1 := by
      refine H.isRt_eq_one_of_sub_mem p hp hpw v₀.asIdeal v₀.isPrime hv₀ _ _ ?_ ?_
        (pow_sub_one_mem v₀ hN₀ H.w_pos.ne' hxw)
      · exact (H.isRt_iff_pow _).2 ⟨p - 1, by rw [← hx]; rfl⟩
      · exact ⟨1, one_pos, by simp⟩
    exact hζ.toInteger_isPrimitiveRoot.dvd_of_pow_eq_one _ h1
  have hsq := H.sqd_sq
  have hc := H.conj_sqd
  have hb0 := H.sqd_ne_zero
  have hb : ∀ σ : H.E ≃ₐ[ℚ] H.E, σ H.sqd = H.sqd ∨ σ H.sqd = -H.sqd := by
    intro σ
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [← map_pow, hsq, map_neg, map_natCast]
  obtain ⟨h1, h2, h3⟩ := splitsC_place hp hs v hv
  have hne : H.conj • v.asIdeal ≠ v.asIdeal := fun heq => H.conj_ne_one (h3 _ heq)
  refine ⟨h1, h2, fun h => hne ((conjPl_iff_smul H.conj v v).1 h), ?_, fun Q hQ v' hvv => ⟨?_, ?_⟩⟩
  · by_contra hn
    push Not at hn
    have hle : H.conj • v.asIdeal ≤ v.asIdeal := by
      intro y hy
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      obtain ⟨z, hz, hzv⟩ := hn _ hy
      have e : z = y := RingOfIntegers.ext (hz.trans (H.conj.apply_symm_apply (y : H.E)))
      exact e ▸ hzv
    obtain ⟨w, hw, -⟩ := existsUnique_conjPl H.conj.toRingEquiv v
    have hw' := (conjPl_iff_smul H.conj v w).1 hw
    apply hne
    rw [hw'] at hle ⊢
    exact w.isMaximal.eq_of_le v.isPrime.ne_top hle
  · exact ((conjPl_iff_mem _ v v').1 hvv _ _ (by simp)).1 hv
  · exact under_eq_iff_under_ne hp hs H.sqd hb0 hb H.conj hc v v' hv ((conjPl_iff_smul H.conj v v').1 hvv) Q hQ
end UpperTheory.HF.Formalism.HC.HostAx
