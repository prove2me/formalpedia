-- Prove2me | solution 1 for Formalism.L2.NC.cycFrob_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:09:35.88212+00:00
-- url     : https://prove2.me/submissions/ae7f7e30-37ba-4a23-a8c7-80acfa81d638

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_38.hex_d2.Thm_Formalism_L2_NC_val_root_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


attribute [local simp] Formalism.L2.NC.HC.mul_χ
attribute [local simp] Formalism.L2.NC.HC.inv_χ
attribute [local simp] Formalism.L2.NC.HC.one_χ

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace Formalism.L2.NC
theorem _root_.solution [IsAlgClosed Ω] [CharZero Ω] (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
    (hpl : ∀ P, IsPlaceOver (pl P) P) (l : ℕ) [Fact l.Prime] : CycFrob pl l := by
  intro P hl σ hσ
  have hlp : 0 < l := (Fact.out : l.Prime).pos
  have hvl : (pl P).valuation (l : Ω) = 1 := by
    have h1 : (pl P).valuation (l : Ω) ≤ 1 := by
      have := (pl P).valuation_le_one (l : pl P)
      simpa using this
    have h2 : ¬ (pl P).valuation (l : Ω) < 1 := by
      intro h
      apply hl
      refine (hpl P (l : 𝓞 E)).1 ?_
      simpa using h
    exact le_antisymm h1 (not_lt.1 h2)
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  rw [map_natCast]
  have hN : l ^ n ≠ 0 := pow_ne_zero _ hlp.ne'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
  have hspec : σ ζ = ζ ^ (((cycZ E Ω l σ : ℤ_[l]ˣ) : ℤ_[l]).toZModPow n).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (G E Ω) Ω σ) ζ hζ.pow_eq_one
  set a := (((cycZ E Ω l σ : ℤ_[l]ˣ) : ℤ_[l]).toZModPow n).val with ha
  set q := normV P
  have hz1 : (pl P).valuation ζ = 1 := val_root_one (pl P) hN hζ.pow_eq_one
  have hfrob := hσ.2 ζ hz1.le
  rw [hspec] at hfrob
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN
  have hζq : ζ ^ q ≠ 0 := pow_ne_zero _ hζ0
  have key : ζ ^ a = ζ ^ q := by
    by_contra hne
    set η := ζ ^ a * (ζ ^ q)⁻¹ with hη
    have hη1 : η ≠ 1 := fun h => hne ((mul_inv_eq_one₀ hζq).1 h)
    have hηN : η ^ (l ^ n) = 1 := by
      rw [hη, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm q, pow_mul, pow_mul, hζ.pow_eq_one,
        one_pow, one_pow, inv_one, mul_one]
    have hvη1 : (pl P).valuation η = 1 := val_root_one (pl P) hN hηN
    have hvη : (pl P).valuation (η - 1) < 1 := by
      have e : η - 1 = (ζ ^ a - ζ ^ q) * (ζ ^ q)⁻¹ := by
        rw [hη, sub_mul, mul_inv_cancel₀ hζq]
      have hq1 : (pl P).valuation (ζ ^ q) = 1 := by rw [map_pow, hz1, one_pow]
      rw [e, map_mul, map_inv₀, hq1, inv_one, mul_one]
      exact hfrob
    have hsum : ∑ i ∈ Finset.range (l ^ n), η ^ i = 0 := by
      rw [geom_sum_eq hη1, hηN, sub_self, zero_div]
    have hNsum : ((l ^ n : ℕ) : Ω) = ∑ i ∈ Finset.range (l ^ n), (1 - η ^ i) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero]
      simp
    have hlt : (pl P).valuation ((l ^ n : ℕ) : Ω) < 1 := by
      rw [hNsum]
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      have e : 1 - η ^ i = -((∑ j ∈ Finset.range i, η ^ j) * (η - 1)) := by
        rw [geom_sum_mul]
        ring
      have hs : (pl P).valuation (∑ j ∈ Finset.range i, η ^ j) ≤ 1 :=
        Valuation.map_sum_le _ fun j _ => by rw [map_pow, hvη1, one_pow]
      rw [e, Valuation.map_neg, map_mul]
      calc (pl P).valuation (∑ j ∈ Finset.range i, η ^ j) * (pl P).valuation (η - 1)
          ≤ 1 * (pl P).valuation (η - 1) := mul_le_mul' hs le_rfl
        _ < 1 := by rw [one_mul]; exact hvη
    rw [Nat.cast_pow, map_pow, hvl, one_pow] at hlt
    exact lt_irrefl _ hlt
  have hdvd : ((l ^ n : ℕ) : ℤ) ∣ (q : ℤ) - (a : ℤ) := by
    have h1 : ζ ^ ((q : ℤ) - (a : ℤ)) = 1 := by
      rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, ← key, div_self (pow_ne_zero _ hζ0)]
    exact (hζ.zpow_eq_one_iff_dvd _).1 h1
  rw [← ZMod.natCast_zmod_val (((cycZ E Ω l σ : ℤ_[l]ˣ) : ℤ_[l]).toZModPow n), ← ha]
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) (q : ℤ) (l ^ n)).2 hdvd
  exact_mod_cast h2
end Formalism.L2.NC
