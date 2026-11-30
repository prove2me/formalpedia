-- Prove2me | solution 1 for GlobalTheory.NewPrime.LocalRing.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:20:45.810171+00:00
-- url     : https://prove2.me/submissions/cc3b97d3-1702-4874-80fe-c901f67d6231

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
import Theorems.hex_0e.hex_49.Thm_GlobalTheory_NewPrime_LocalRing_aeval_C_mul_X_coeff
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



set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing
namespace GlobalTheory.NewPrime.LocalRing
theorem _root_.solution {ι L : Type} [Fintype ι] [Field L] [Infinite L] (K : Set ι)
    (F : MvPolynomial ι L) (m : ι →₀ ℕ) (hK : ∀ q ∈ K, m q = 0) (hm : F.coeff m ≠ 0) :
    ∃ b : ι → L, (∀ q ∈ K, b q = 0) ∧ (∀ q ∉ K, b q ≠ 0) ∧
      (MvPolynomial.aeval (fun q => C (b q) * X) F : L[X]).coeff m.degree ≠ 0 := by
  classical
  let H : MvPolynomial ι L := ∑ m' ∈ F.support.filter
      (fun m' => m'.degree = m.degree ∧ ∀ q ∈ K, m' q = 0), MvPolynomial.monomial m' (F.coeff m')
  have hHm : H.coeff m = F.coeff m := by
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hm, rfl, hK⟩)
  let P : MvPolynomial ι L := H * ∏ q ∈ Finset.univ.filter (fun q => q ∉ K), MvPolynomial.X q
  have hP : P ≠ 0 := by
    apply mul_ne_zero
    · intro h0
      apply hm
      rw [← hHm, h0, MvPolynomial.coeff_zero]
    · exact Finset.prod_ne_zero_iff.2 fun q _ => MvPolynomial.X_ne_zero q
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (MvPolynomial.funext fun x => by simpa using hcon x)
  have hxH : MvPolynomial.eval x H ≠ 0 := fun h0 => hx (by simp [P, h0])
  have hxq : ∀ q ∉ K, x q ≠ 0 := by
    intro q hq h0
    apply hx
    simp only [P, map_mul, map_prod, MvPolynomial.eval_X]
    rw [Finset.prod_eq_zero (i := q) (by simp [hq]) h0, mul_zero]
  refine ⟨fun q => if q ∈ K then 0 else x q, fun q hq => by simp [hq],
    fun q hq => by simp [hq, hxq q hq], ?_⟩
  have key : MvPolynomial.eval x H = ∑ m' ∈ F.support, if m'.degree = m.degree then
      F.coeff m' * ∏ q, (if q ∈ K then 0 else x q) ^ m' q else 0 := by
    simp only [H, Finset.sum_filter, map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    by_cases hd : m'.degree = m.degree
    · by_cases hz : ∀ q ∈ K, m' q = 0
      · rw [if_pos ⟨hd, hz⟩, if_pos hd, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
        congr 1
        refine Finset.prod_congr rfl fun q _ => ?_
        by_cases hq : q ∈ K
        · simp [hq, hz q hq]
        · simp [hq]
      · rw [if_neg (fun h => hz h.2), if_pos hd, map_zero]
        push Not at hz
        obtain ⟨q, hq, hq0⟩ := hz
        rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq, hq0]), mul_zero]
    · rw [if_neg (fun h => hd h.1), if_neg hd, map_zero]
  rw [aeval_C_mul_X_coeff, ← key]
  exact hxH
end GlobalTheory.NewPrime.LocalRing
