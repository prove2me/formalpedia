-- Prove2me | solution 1 for GlobalTheory.TwistDet.exists_splitK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:07:20.860715+00:00
-- url     : https://prove2.me/submissions/9ff2582c-515a-4638-a25c-325c42cd9c66

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Theorems.hex_e8.hex_5b.Thm_GlobalTheory_TwistDet_prime_normV
import Theorems.hex_42.hex_20.Thm_Formalism_BasicNotions_primeClass_eq_splitK_iff
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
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
import Theorems.hex_99.hex_c5.Thm_UpperTheory_Small_not_mem_of_ramIdx_one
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
namespace GlobalTheory.TwistDet
theorem _root_.solution {v : PlE D.host} (h : v.asIdeal.inertiaDeg ℤ = 1) (he : eWL D.host.E v = 1)
    (hodd : Odd (normV v))
    (hq : v ∉ placesOver D.host.E D.host.q) (hd : v ∉ placesOver D.host.E D.host.d) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ D.host.cls p = .splitK ∧ ((p : 𝓞 D.host.E) ∈ v.asIdeal) := by
  have hp := prime_normV h
  have hmem : ((normV v : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal := by
    have h2 : Ideal.absNorm v.asIdeal = normV v := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    exact h2 ▸ Ideal.absNorm_mem v.asIdeal
  refine ⟨normV v, hp, hodd, ?_, hmem⟩
  have n2 : normV v ∉ D.host.small := UpperTheory.Small.not_mem_of_ramIdx_one D.host hp v hmem he
  have nq : normV v ≠ D.host.q := fun e => hq (show ((D.host.q : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal from e ▸ hmem)
  have nd : normV v ≠ D.host.d := fun e => hd (show ((D.host.d : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal from e ▸ hmem)
  have hb : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := D.host.sqd_sq
  have hi : IsIntegral ℤ D.host.sqrtMinusD :=
    IsIntegral.of_pow two_pos (hb ▸ (isIntegral_natCast (R := ℤ) _).neg)
  let b : 𝓞 D.host.E := ⟨_, hi⟩
  have hb' : b * b = -(D.host.d : 𝓞 D.host.E) := by
    apply RingOfIntegers.ext
    rw [← sq]
    push_cast
    exact hb
  have : Fact (normV v).Prime := ⟨hp⟩
  have : Finite (𝓞 D.host.E ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero hp.ne_zero
  let := Fintype.ofFinite (𝓞 D.host.E ⧸ v.asIdeal)
  let e := ZMod.ringEquivOfPrime (𝓞 D.host.E ⧸ v.asIdeal) hp (Nat.card_eq_fintype_card.symm)
  have hsq : IsSquare (((-(D.host.d : ℤ) : ℤ)) : ZMod (normV v)) :=
    ⟨e.symm (Ideal.Quotient.mk _ b), by rw [← map_mul, ← map_mul, hb']; simp⟩
  have hne : (((-(D.host.d : ℤ) : ℤ)) : ZMod (normV v)) ≠ 0 := by
    rw [Int.cast_neg, neg_ne_zero, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd => nd ((Nat.prime_dvd_prime_iff_eq hp D.host.hyp.2.1).1 hdvd)
  have hj : jacobiSym (-(D.host.d : ℤ)) (normV v) = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff _ hne).2 hsq
  exact (primeClass_eq_splitK_iff _).2 ⟨n2, nq, nd, hj⟩
end GlobalTheory.TwistDet
