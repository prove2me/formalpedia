-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.expansion_of_param_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:43.602227+00:00
-- url     : https://prove2.me/submissions/8cd21d87-a0eb-4ec9-a9a9-747a9f220190

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_c1.hex_15.Thm_Formalism_MainNotions_BesselShellMomentBounds_iterated_difference_operator_bound
import Theorems.hex_39.hex_37.Thm_Formalism_MainNotions_BesselShellMomentBounds_wordOf_prod
import Theorems.hex_b0.hex_09.Thm_Formalism_MainNotions_BesselShellMomentBounds_wordOf_sum
import Theorems.hex_78.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_wordOf_length
import Theorems.hex_f6.hex_6e.Thm_Formalism_MainNotions_BesselShellMomentBounds_mulOp_list
import Theorems.hex_d5.hex_b3.Thm_Formalism_MainNotions_BesselShellMomentBounds_int_l1_norm_cast_sum_abs
import Theorems.hex_7a.hex_ca.Thm_Formalism_MainNotions_BesselShellMomentBounds_int_l1_norm_add_le
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.P Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq Cb : ℝ) (h : FamilyDerivativeExpansion D Ch Cg Cq Cb) :
    Formalism.MainNotions.OnePlaceEstimates.BesselExpansionCoefficientSum D Ch Cg Cq Cb := by
  classical
  intro L μsec ka b κ p Hν _ _ _ σν fν hκ hL hR hsec hfam _ α hα
  have hb0 : 0 ≤ b := by
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, hlam, -⟩, -, -⟩ := hL
    exact le_trans (abs_nonneg _) (hlam ⟨0, by omega⟩)
  let X := {q : (Fin D.R.rS → ℂ) × ℂ // (∀ i, q.1 i ≠ 0) ∧
    Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z' < Complex.normSq q.2}
  let jh : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) → (X → (L.Wq →L[ℂ] L.Wp)) :=
    fun ν q => L.J (fν ν) (bigCell D.R.k D.R.rS q.1.1 (μsec q.1.2))
  let φ : Fin (D.R.rS + 1) → X → ℂ := fun l q => Dbig ((l : ℕ) + 1) q.1
  have key := iterated_difference_operator_bound (X → (L.Wq →L[ℂ] L.Wp)) (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) (Fin (D.R.rS + 1)) jh
    (fun l => mulOp (φ l)) (fun l => (l : ℕ) + 1) nat1 (b ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2))
    ((D.R.rS + 1) * p) (Real.rpow_nonneg hb0 _) int_l1_norm_add_le (by simp [nat1])
    (by
      intro μ l hμ
      obtain ⟨a, ha1, ha2, ha3⟩ := h L μsec ka b κ p Hν σν fν hκ hL hR hsec hfam μ l
        (by rw [int_l1_norm_cast_sum_abs]; exact_mod_cast hμ)
      refine ⟨a, ?_, ha2, ?_⟩
      · funext q
        have := ha3 q.1 q.2.1 q.2.2
        show Dbig ((l : ℕ) + 1) q.1 • L.J (fν μ) _ = _
        rw [this]
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
        rfl
      · intro ν hν
        have := ha1 ν hν
        rw [int_l1_norm_cast_sum_abs] at this
        exact_mod_cast this)
    0 (wordOf (List.finRange (D.R.rS + 1)) α)
  have hlen : (wordOf (List.finRange (D.R.rS + 1)) α).length = ∑ l, α l := by
    rw [wordOf_length, Fin.sum_univ_def]
  have hwt : ((wordOf (List.finRange (D.R.rS + 1)) α).map fun l : Fin (D.R.rS + 1) => (l : ℕ) + 1).sum ≤
      (D.R.rS + 1) * ∑ l, α l := by
    rw [wordOf_sum, ← Fin.sum_univ_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ l.2
  obtain ⟨a, ha1, ha2, ha3⟩ := key (by
    have : nat1 (0 : Fin (2 * D.R.rS + D.R.k + 1) → ℤ) = 0 := by simp [nat1]
    rw [this, zero_add]
    exact hwt.trans (Nat.mul_le_mul_left _ hα))
  refine ⟨⇑a, a.hasFiniteSupport, ?_, ?_, ?_⟩
  · intro ν hν
    rw [int_l1_norm_cast_sum_abs]
    exact_mod_cast (ha3 ν (Finsupp.mem_support_iff.2 hν)).trans hwt
  · rw [tsum_eq_sum (s := a.support) (fun ν hν => by simp [Finsupp.notMem_support_iff.1 hν])]
    refine le_trans ha2 (le_of_eq ?_)
    rw [hlen, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
  · intro q hq1 hq2
    have e := congrFun ha1 ⟨q, hq1, hq2⟩
    rw [mulOp_list] at e
    rw [tsum_eq_sum (s := a.support) (fun ν hν => by simp [Finsupp.notMem_support_iff.1 hν])]
    have e2 : ((wordOf (List.finRange (D.R.rS + 1)) α).map fun l => φ l ⟨q, hq1, hq2⟩).prod = Dpow α q := by
      rw [wordOf_prod, ← Fin.prod_univ_def]
      rfl
    rw [e2] at e
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, zero_add] at e
    exact e
end Formalism.MainNotions.BesselShellMomentBounds
