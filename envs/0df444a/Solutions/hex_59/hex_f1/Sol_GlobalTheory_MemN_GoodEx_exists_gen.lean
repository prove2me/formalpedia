-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:03.490029+00:00
-- url     : https://prove2.me/submissions/cb79baec-dbe4-47fd-821f-641c2c6e0415

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_6c.hex_ad.Thm_GlobalTheory_MemN_GoodEx_exc_of_dvd
import Theorems.hex_50.hex_0a.Thm_GlobalTheory_MemN_GoodEx_pow_of_dvd
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_MemN_GoodEx_frob_fix
import Theorems.hex_9a.hex_f4.Thm_GlobalTheory_MemN_GoodEx_pow_deg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_33.hex_3c.Thm_GlobalTheory_CuspGL_minpoly_natDegree_dvd_iff_pow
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
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution (hg4 : g % 4 = 1) {d : ℕ} (hd : 2 ≤ d) (T : Finset (ZMod g)ˣ) (hT : T.card + 1 < g) :
    ∃ x : Fbar g, Gen d T x := by
  have hp : g.Prime := Fact.out
  have hg := hp.two_le
  have hd1 : 1 < g ^ d := Nat.one_lt_pow (by omega) hp.one_lt
  haveI : NeZero (g ^ d - 1) := ⟨by omega⟩
  haveI : NeZero ((g ^ d - 1 : ℕ) : ZMod g) := ⟨by
    rw [Nat.cast_sub hd1.le]
    simp [show d ≠ 0 by omega]⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Fbar g) (g ^ d - 1)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let A := algebraMap (ZMod g) (Fbar g)
  have hA0 : ∀ c : (ZMod g)ˣ, A c ≠ 0 := fun c => by simp [A]
  have core : ∀ (c : (ZMod g)ˣ) (n a : ℕ), ((A c * ζ) ^ n) ^ g ^ a = (A c * ζ) ^ n → g ^ d - 1 ∣ (g ^ a - 1) * n := by
    intro c n a h
    rw [← pow_mul, mul_comm n, pow_mul, mul_pow (A c), frob_fix, mul_pow, mul_pow] at h
    have h1 := mul_left_cancel₀ (pow_ne_zero _ (hA0 c)) h
    have h2 : 1 ≤ g ^ a := Nat.one_le_pow _ _ hp.pos
    rw [← hζ.pow_eq_one_iff_dvd]
    apply mul_right_cancel₀ (pow_ne_zero n hζ0)
    rw [one_mul, pow_mul, ← mul_pow, ← pow_succ, Nat.sub_add_cancel h2, h1]
  have bad : ∀ (c t : (ZMod g)ˣ) (l s : ℕ), l.Prime → (A c * ζ) ^ l ^ s = A t ^ l ^ s →
      (∃ t, g ^ d - 1 = (g - 1) * l ^ (t + 1)) ∧ ¬ l ∣ g - 1 := by
    intro c t l s hl h
    refine pow_of_dvd (s := s) hg hg4 hd hl ?_
    have := core c (l ^ s) 1 (by rw [h, ← map_pow, frob_fix])
    rwa [pow_one] at this
  obtain ⟨c, hc⟩ : ∃ c : (ZMod g)ˣ, ∀ l s : ℕ, l.Prime → ∀ t ∈ T, (A c * ζ) ^ l ^ s ≠ A t ^ l ^ s := by
    by_contra hne
    push Not at hne
    choose l s hl t ht h using hne
    have hinj : Function.Injective t := by
      intro c c' htt
      obtain ⟨⟨u, hu⟩, hn⟩ := bad c _ _ _ (hl c) (h c)
      obtain ⟨⟨u', hu'⟩, -⟩ := bad c' _ _ _ (hl c') (h c')
      have hll : l c = l c' := by
        have h1 : l c ^ (u + 1) = l c' ^ (u' + 1) := Nat.eq_of_mul_eq_mul_left (by omega) (hu.symm.trans hu')
        exact (Nat.prime_dvd_prime_iff_eq (hl c) (hl c')).1
          ((hl c).dvd_of_dvd_pow (h1 ▸ dvd_pow_self _ (by omega)))
      have h1 := h c
      have h2 := h c'
      rw [← hll, ← htt] at h2
      have h3 : (A c * ζ) ^ l c ^ (s c + s c') = (A c' * ζ) ^ l c ^ (s c + s c') := by
        rw [pow_add, pow_mul, h1, pow_right_comm, ← h2, pow_right_comm, ← pow_mul]
      rw [mul_pow, mul_pow] at h3
      have h4 := mul_right_cancel₀ (pow_ne_zero _ hζ0) h3
      rw [← map_pow, ← map_pow] at h4
      have h5 : c ^ l c ^ (s c + s c') = c' ^ l c ^ (s c + s c') := Units.ext (by simpa using A.injective h4)
      have hcop : Nat.Coprime (Nat.card (ZMod g)ˣ) (l c ^ (s c + s c')) := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units]
        exact (((hl c).coprime_iff_not_dvd.2 hn).symm).pow_right _
      exact (powCoprime hcop).injective h5
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := T) t (fun c _ => ht c) hinj.injOn
    rw [Finset.card_univ, ZMod.card_units] at this
    omega
  refine ⟨A c * ζ, mul_ne_zero (hA0 c) hζ0, ?_, fun l s a hl ha had h => exc_of_dvd hg ha had hl (core c _ a h), hc⟩
  have h1 : (minpoly (ZMod g) (A c * ζ)).natDegree ∣ d := by
    rw [GlobalTheory.CuspGL.minpoly_natDegree_dvd_iff_pow (F := ZMod g), Nat.card_zmod, mul_pow, frob_fix]
    congr 1
    rw [← Nat.sub_add_cancel hd1.le, pow_succ, hζ.pow_eq_one, one_mul]
  by_contra hne
  have h2 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) h1) hne
  have h3 := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod g) (A c * ζ))
  have h4 := core c 1 _ (by rw [pow_one]; exact pow_deg _)
  have h5 : 1 < g ^ (minpoly (ZMod g) (A c * ζ)).natDegree := Nat.one_lt_pow h3.ne' hp.one_lt
  have h6 := Nat.pow_lt_pow_right hp.one_lt h2
  have := Nat.le_of_dvd (by omega) h4
  omega
end GlobalTheory.MemN.GoodEx
