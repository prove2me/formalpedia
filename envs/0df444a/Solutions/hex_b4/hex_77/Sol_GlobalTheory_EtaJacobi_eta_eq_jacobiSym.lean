-- Prove2me | solution 1 for GlobalTheory.EtaJacobi.eta_eq_jacobiSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:09:01.695199+00:00
-- url     : https://prove2.me/submissions/6bca7dbb-b227-46b5-a411-e3e6e132f173

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Theorems.hex_74.hex_1d.Thm_GlobalTheory_EtaJacobi_jacobi_flip
import Theorems.hex_4b.hex_63.Thm_GlobalTheory_EtaJacobi_pow_prime_pow
import Theorems.hex_39.hex_c5.Thm_GlobalTheory_EtaJacobi_frob_eq
import Theorems.hex_6a.hex_70.Thm_GlobalTheory_EtaJacobi_card_aboveF
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_7e.hex_63.Thm_Formalism_FrobeniusOrbits_galE_bE
import Theorems.hex_22.hex_02.Thm_Formalism_FrobeniusOrbits_galE_conjE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_f4.hex_73.Thm_Formalism_HC_HostAx_galE_bE
import Theorems.hex_85.hex_04.Thm_Formalism_HC_HostAx_galE_conjE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped Pointwise
open GlobalTheory GlobalTheory.EtaJacobi
open Classical
namespace GlobalTheory.EtaJacobi
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (v : HeightOneSpectrum (𝓞 H.F)),
    ((H.d : ℕ) : 𝓞 H.F) ∉ v.asIdeal →
    (if (aboveF (L := H.E) H.F v).card = 1 then (-1 : ℤ) else 1) =
      jacobiSym (Ideal.absNorm v.asIdeal : ℕ) H.d := by
  intro R H v hv
  have hCM : IsCMField H.E := H.isCMField_hostE
  have hcc : ∀ x : H.E, IsCMField.complexConj H.E x = H.conj x := fun x => by
    apply H.φ₀.injective
    rw [NumberField.IsCMField.complexEmbedding_complexConj, H.conjE_apply]
  have hsm : ∀ x : 𝓞 H.E, IsCMField.complexConj H.E • x = H.conj • x := fun x =>
    RingOfIntegers.ext (hcc x)
  have hd16 : H.d % 16 = 7 := H.hyp.2.2.2.1
  rw [card_aboveF]
  have hvp := v.isPrime
  obtain ⟨⟨P, hPp, hPo⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver v.asIdeal (𝓞 H.E)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
  have hunder : P.under (𝓞 H.F) = v.asIdeal := hPo.over.symm
  have hmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have hfin : Finite (𝓞 H.E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  letI := Ideal.Quotient.field P
  obtain ⟨p, hchar⟩ := CharP.exists (𝓞 H.E ⧸ P)
  have hp : p.Prime := CharP.char_is_prime (𝓞 H.E ⧸ P) p
  haveI : Fact p.Prime := ⟨hp⟩
  have hpP : (p : 𝓞 H.E) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hPZ : P.LiesOver (Ideal.span {(p : ℤ)}) := by
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    refine ⟨hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact hpP
  have hvZ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.tower_bot P v.asIdeal _
  have hN := Ideal.pow_inertiaDeg p v.asIdeal
  set f := v.asIdeal.inertiaDeg ℤ
  rw [← hN, Nat.cast_pow, jacobiSym.pow_left]
  by_cases hp2 : p = 2
  · have h2N : p ∣ H.condN := by
      rw [hp2]
      exact ((dvd_pow_self 2 (Nat.succ_ne_zero _)).trans H.tower_dvd).trans
        (Dvd.dvd.mul_right (dvd_mul_right _ _) _)
    have he := H.der.eta.2.2 p h2N P
    unfold Formalism.HC.HostRaw.etaF at he
    change (if (Ideal.primesOver (P.under (𝓞 H.F)) (𝓞 H.E)).ncard = 2 then (1 : ℤ) else -1) = 1 at he
    rw [hunder] at he
    have h2 : (Ideal.primesOver v.asIdeal (𝓞 H.E)).ncard = 2 := by
      by_contra hc
      rw [if_neg hc] at he
      exact absurd he (by decide)
    have hj : jacobiSym (p : ℤ) H.d = 1 := by
      rw [hp2, Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_pos (by omega)]
    rw [h2, hj, if_neg (by decide), one_pow]
  · have hunr : ∀ P : Ideal (𝓞 H.E), P.IsPrime → P ≠ ⊥ →
        ¬ ∀ x : 𝓞 H.E, IsCMField.complexConj H.E • x - x ∈ P :=
      fun P hP hP0 hx => H.der.unramEF P hP hP0 (fun x => hsm x ▸ hx x)
    have hsq := H.sqd_sq
    have hint : IsIntegral ℤ (H.sqd) := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [hsq]
      exact (isIntegral_natCast _).neg
    let β : 𝓞 H.E := ⟨_, hint⟩
    have hβsq : β ^ 2 = -(H.d : 𝓞 H.E) := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 H.E) H.E (β ^ 2) = algebraMap (𝓞 H.E) H.E (-(H.d : 𝓞 H.E))
      rw [map_pow, map_neg, map_natCast]
      exact hsq
    have hcβ : IsCMField.complexConj H.E • β = -β := by
      apply RingOfIntegers.ext
      have h1 := H.galE_bE H.conj
      rw [H.galE_conjE] at h1
      change IsCMField.complexConj H.E (H.sqd) = -(H.sqd)
      rw [hcc, h1]
      simp [Formalism.HC.Frame.cc, c0]
    have hfr := Ideal.Quotient.eq.mpr (frob_eq H.E hunr P hP0 β)
    rw [hunder, ← hN, map_pow, hcβ] at hfr
    have hx : (Ideal.Quotient.mk P β) ^ 2 = ((-(H.d : ℤ) : ℤ) : 𝓞 H.E ⧸ P) := by
      rw [← map_pow, hβsq]; simp
    have hdP : ((H.d : ℕ) : 𝓞 H.E ⧸ P) ≠ 0 := by
      intro h0
      apply hv
      rw [← hunder, Ideal.mem_comap, map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact h0
    have hx0 : Ideal.Quotient.mk P β ≠ 0 := by
      intro h0
      rw [h0] at hx
      apply hdP
      simpa using hx
    rw [pow_prime_pow p hp2 _ _ hx f] at hfr
    rw [jacobi_flip (hp.odd_of_ne_two hp2) (by omega), ← jacobiSym.legendreSym.to_jacobiSym]
    have hs : legendreSym p (-(H.d : ℤ)) ^ f = 1 ∨ legendreSym p (-(H.d : ℤ)) ^ f = -1 := by
      have hne : ((-(H.d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg, Int.natCast_dvd_natCast] at h0
        exact hdP ((CharP.cast_eq_zero_iff _ p _).mpr h0)
      rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1
      · left; rw [h1, one_pow]
      · rw [h1]; exact neg_one_pow_eq_or ℤ f
    have h2 : (2 : 𝓞 H.E ⧸ P) ≠ 0 := by
      intro h0
      have : p ∣ 2 := (CharP.cast_eq_zero_iff (𝓞 H.E ⧸ P) p 2).mp (by simpa using h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have hneg : Ideal.Quotient.mk P β ≠ -Ideal.Quotient.mk P β := by
      intro h0
      have : 2 * Ideal.Quotient.mk P β = 0 := by linear_combination h0
      exact (mul_ne_zero h2 hx0) this
    split_ifs at hfr ⊢ with hc
    · rcases hs with hs | hs
      · rw [hs, map_neg] at hfr
        exact absurd (by simpa using hfr.symm) hneg
      · exact hs.symm
    · rcases hs with hs | hs
      · exact hs.symm
      · rw [hs] at hfr
        exact absurd (by simpa using hfr) hneg
end GlobalTheory.EtaJacobi
