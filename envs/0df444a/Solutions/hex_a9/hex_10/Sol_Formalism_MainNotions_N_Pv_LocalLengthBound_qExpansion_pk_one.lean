-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.qExpansion_pk_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:56:06.542063+00:00
-- url     : https://prove2.me/submissions/720f82a3-82d7-490b-a12b-4b702b94e38c

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_23.hex_04.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_prime_natCast_ne_zero
import Theorems.hex_7a.hex_ea.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_add_alt
import Theorems.hex_37.hex_26.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_sub_alt
import Theorems.hex_65.hex_46.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_mul_alt
import Theorems.hex_c6.hex_07.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_algebraMap
import Theorems.hex_5e.hex_ff.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_qP
import Theorems.hex_d2.hex_0d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_pow_alt
import Theorems.hex_2f.hex_67.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_exists_qExpansion
import Theorems.hex_12.hex_08.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_unique
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_eat_qP
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_28.hex_ed.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_A__d7c9d5354d52
import Theorems.hex_4f.hex_b2.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_w_A__0fa08ac99356
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {W : LocWach PD LL O v n}
variable [IsDomain O] [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hpu : ¬ IsUnit ((PD.p : ℕ) : O))
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hinj : Function.Injective (algebraMap O LL)) (a : ZMod n) (ζ : LL)
    (hζ : IsPrimitiveRoot ζ PD.p) :
    ∃ ε u : PowerSeries O, IsUnit ε ∧ IsUnit u ∧
      QExpansionAlt W a (Formalism.MainNotions.LiftingTheory.pk W 1) (C ((PD.p : ℕ) : O) * ε + u * X ^ PD.p) := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.2.1
  rw [Formalism.MainNotions.UnusedSlot80.ToolsR.eat_qP] at hw
  have hwm : (w : LetA O n) ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.ToolsR.w_AΔ hR (prime_natCast_ne_zero W) hw
  have hwi : ((w⁻¹ : (LetA O n)ˣ) : LetA O n) ∈ W.AΔ := by
    refine Formalism.MainNotions.UnusedSlot80.ToolsR.cancel_AΔ hwm (fun i => ?_) (by rw [Units.mul_inv]; exact W.AΔ.one_mem)
    intro h0
    have := congrFun (Units.mul_inv w) i
    rw [Pi.mul_apply, h0, zero_mul, Pi.one_apply] at this
    exact zero_ne_one this
  obtain ⟨Fw, hFw⟩ := exists_qExpansion hR hpu a _ hwm
  obtain ⟨Fw', hFw'⟩ := exists_qExpansion hR hpu a _ hwi
  have hone : Fw * Fw' = 1 := by
    have h1 := qExpansion_mul_alt hR hFw hFw'
    rw [Units.mul_inv] at h1
    have h2 : QExpansionAlt W a (1 : LetA O n) 1 := by simpa using (qExpansion_algebraMap (W := W) a 1)
    exact qExpansion_unique hR hA hinj a ζ hζ h1 h2
  have hFwu : IsUnit Fw := ⟨⟨Fw, Fw', hone, by rw [mul_comm]; exact hone⟩, rfl⟩

  have hpk : Formalism.MainNotions.LiftingTheory.pk W 1 = (w : LetA O n) * (qP W - algebraMap O (LetA O n) ((PD.p : ℕ) : O)) *
      qP W ^ (PD.p - 1) + algebraMap O (LetA O n) ((PD.p : ℕ) : O) := by
    have e1 : Formalism.MainNotions.LiftingTheory.pk W 1 = W.φA W.π₀ + ((PD.p : ℕ) : LetA O n) := by
      simp [Formalism.MainNotions.LiftingTheory.pk, Formalism.MainNotions.LiftingTheory.qp, map_natCast]
    have e2 : W.π₀ = qP W - ((PD.p : ℕ) : LetA O n) := by simp [qP]
    rw [e1, hw, e2, map_natCast]
  have hc : QExpansionAlt W a (Formalism.MainNotions.LiftingTheory.pk W 1)
      (Fw * (X - C ((PD.p : ℕ) : O)) * X ^ (PD.p - 1) + C ((PD.p : ℕ) : O)) := by
    rw [hpk]
    exact qExpansion_add_alt (qExpansion_mul_alt hR (qExpansion_mul_alt hR hFw (qExpansion_sub_alt (qExpansion_qP hR a)
      (qExpansion_algebraMap a _))) (qExpansion_pow_alt hR (qExpansion_qP hR a) _)) (qExpansion_algebraMap a _)
  refine ⟨1 - Fw * X ^ (PD.p - 1), Fw, ?_, hFwu, ?_⟩
  · rw [isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_pow, constantCoeff_X,
      zero_pow (by have := PD.hp.two_le; omega), mul_zero, sub_zero]
    exact isUnit_one
  · have hXl : (X : PowerSeries O) ^ PD.p = X * X ^ (PD.p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel PD.hp.one_le]
    have e : C ((PD.p : ℕ) : O) * (1 - Fw * X ^ (PD.p - 1)) + Fw * X ^ PD.p =
        Fw * (X - C ((PD.p : ℕ) : O)) * X ^ (PD.p - 1) + C ((PD.p : ℕ) : O) := by
      rw [hXl]; ring
    rw [e]; exact hc
end Formalism.MainNotions.N.Pv.LocalLengthBound
