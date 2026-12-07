-- Prove2me | solution 1 for GlobalTheory.InertEigSat.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:59:03.978495+00:00
-- url     : https://prove2.me/submissions/9807b031-3671-4e22-8e1f-aadfe8bbb73e

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_7f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInertLocalDatumAtInertPlace
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Definitions.hex_ff.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonal
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompact
import Definitions.hex_41.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEq
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutside
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeEqZpowStdInertCompletionStatement
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValMulVecLe
import Theorems.hex_a8.hex_55.Thm_GlobalTheory_InertEigSat_exists_scalar
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_AdelicU_SelfDual_isLattice_frameLat
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_AdelicU_SelfDual_isSelfDualAt_frameLat
import Theorems.hex_4e.hex_4e.Thm_GlobalTheory_AdelicU_Supp_emb_mem_KsphC
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_CuspRep_CuspSub_exists_scalar
import Theorems.hex_7e.hex_96.Thm_GlobalTheory_Doubling_isLattice_frameLat
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_FinWeilForm_exists_scalar
import Theorems.hex_20.hex_bb.Thm_GlobalTheory_HeckeDual_isLattice_frameLat
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_3e.hex_db.Thm_GlobalTheory_InertDoubleCoset_mem_range_iff
import Theorems.hex_38.hex_5e.Thm_GlobalTheory_InertUmax_mem_Umax_of_trivOutside_of_loc_integral
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_LFun_HeckeScalar_exists_scalar
import Theorems.hex_79.hex_9b.Thm_GlobalTheory_LFun_InertChart_isFrameAt_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f1.hex_66.Thm_GlobalTheory_LFun_exists_isInertChart
import Theorems.hex_80.hex_d9.Thm_GlobalTheory_LFun_finMat_map_compAt
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_Vol_cmData_isCMExt_and_gram_isHermND
import Theorems.hex_90.hex_b0.Thm_GlobalTheory_PlaceComp_StabLoc_mem_range_iff
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_86.hex_84.Thm_GlobalTheory_SatInd_CosetFin_entries_int
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ec.hex_a4.Thm_GlobalTheory_SplitCentral_exists_scalar
import Theorems.hex_8d.hex_06.Thm_GlobalTheory_T_exists_trivOutside_inertDatum_local_eq
import Theorems.hex_d9.hex_49.Thm_GlobalTheory_WeilUniq_exists_scalar
import Theorems.hex_65.hex_5e.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_unram
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertEigSat
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult GlobalTheory.AdelicU GlobalTheory.LFun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
set_option maxHeartbeats 2000000
namespace GlobalTheory.InertEigSat
theorem _root_.solution {hF : D.host.F = maximalRealSubfield D.host.E} {PV : principalLevelFrame.RowPsi V V.rank}
    (hs : GlobalTheory.NJoin.StdFrame hF PV) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : Formalism.UG.IsInertAt D.host.F D.host.E (w.under (𝓞 D.host.F)) w)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))} (Dv : InertDatum D.host.E V.rank v w)
    (hc : IsConjAt D.sp.cm.sig (rfl : w.under (𝓞 D.host.F) = _) Dv.σw)
    (he : ∀ z, Dv.e (ReciprocityTheory.Aut.compAt D.host.E v (Formalism.IndefR.principalLevelFrame.tensCastR hF z)) = GlobalTheory.LFun.compAt D.host.F w z)
    (ht : ∀ κ : GAf D.host.E V.rank,
      TrivOutside {v} κ ↔ PV.ψ κ ∈ (emb D.sp.cm.sig V.gram (w.under (𝓞 D.host.F))).range) :
    ∃ a, IsFrameAt w (frameLat V) a ∧ ∀ κ, a⁻¹ * locMat D.sp.cm.sig V.gram (rfl : w.under (𝓞 D.host.F) = _)
      (proj D.sp.cm.sig V.gram _ (PV.ψ κ)) * a = Dv.loc κ := by
  obtain ⟨⟨β, β', hb1, hb2, hK⟩, hUm⟩ := hs
  set φ := GlobalTheory.LFun.compAt D.host.F w
  let b : GL (Fin V.rank) (w.adicCompletion D.host.E) := ⟨β.map φ, β'.map φ,
    by rw [← Matrix.map_mul, hb1, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← Matrix.map_mul, hb2, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  have key : ∀ κ, locMat D.sp.cm.sig V.gram (rfl : w.under (𝓞 D.host.F) = _) (proj D.sp.cm.sig V.gram _ (PV.ψ κ)) =
      b * (Dv.P * Dv.loc κ * Dv.P⁻¹) * b⁻¹ := by
    intro κ
    rw [InertDatum.loc, mul_assoc Dv.P, mul_inv_cancel_right, mul_inv_cancel_left]
    refine Units.ext ?_
    rw [← finMat_map_compAt, hK, Matrix.map_mul, Matrix.map_mul, Units.val_mul, Units.val_mul]
    congr 2
    refine Matrix.ext fun i j => ?_
    have := he ((Formalism.IndefR.principalLevelFrame.tensCastR hF).symm (κ.1.1 i j))
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hL := GlobalTheory.HeckeDual.isLattice_frameLat V
  have hH := (GlobalTheory.Mem.Vol.cmData_isCMExt_and_gram_isHermND _ _ D.sp.cm).2 V
  have hd := GlobalTheory.AdelicU.SelfDual.isSelfDualAt_frameLat D V (w.under (𝓞 D.host.F))
  obtain ⟨e₀, ⟨-, ⟨a₀, ha₀, -, e1⟩, e2⟩, -⟩ := (((exists_isInertChart _ (isCMExt_host D) _).2 w rfl hw).2.2.2.2 _ hc).2
    _ _ _ hH hL.fg hL.span_eq_top hd
  have hP := (GlobalTheory.InertDoubleCoset.mem_range_iff _ _).1 Dv.Pint
  obtain ⟨c, hc0, hcz⟩ := exists_scalar Dv.unram (a₀⁻¹ * b) fun U hU i1 i2 => by
    have hy : Dv.P⁻¹ * U * Dv.P ∈ Formalism.UG.GU Dv.σw V.rank := by
      have h1 : Formalism.UG.cT Dv.σw U.1 * U.1 = 1 := by
        have : Formalism.UG.cT Dv.σw U.1 * 1 * U.1 = 1 := hU
        rwa [Matrix.mul_one] at this
      show Formalism.UG.cT Dv.σw (Dv.P⁻¹ * U * Dv.P).1 * Formalism.UG.antiJ _ _ * (Dv.P⁻¹ * U * Dv.P).1 = Formalism.UG.antiJ _ _
      conv_lhs => rw [← Dv.Panti]
      rw [← Matrix.mul_assoc, ← Formalism.UG.cT_mul, Matrix.mul_assoc, ← Units.val_mul, mul_assoc Dv.P⁻¹,
        mul_inv_cancel_left, Units.val_mul, Formalism.UG.cT_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, h1,
        Matrix.one_mul, Dv.Panti]
    obtain ⟨κ, hκ, eκ⟩ := GlobalTheory.T.exists_trivOutside_inertDatum_local_eq _ _ v w Dv _ hy
    have hUi : U ∈ (Formalism.UG.bc (n := Fin V.rank) (Formalism.UG.intL (w.adicCompletion D.host.E)).subtype).range :=
      (GlobalTheory.InertDoubleCoset.mem_range_iff _ _).2 ⟨i1, i2⟩
    have hκU : κ ∈ Umax D.host.E V.rank := GlobalTheory.InertUmax.mem_Umax_of_trivOutside_of_loc_integral _ _ v w Dv κ hκ
      (by rw [eκ]; exact ((GlobalTheory.InertDoubleCoset.mem_range_iff _ _).1
            (mul_mem (mul_mem (inv_mem Dv.Pint) hUi) Dv.Pint)).1)
    obtain ⟨x, hx⟩ := (ht κ).1 hκ
    have hxs := (Supp.emb_mem_KsphC V x).1 (by rw [hx]; exact (hUm κ).1 hκU)
    have h5 := GlobalTheory.SatInd.CosetFin.entries_int ((e2 x).1 hxs)
    have h6 : (e₀ x : GL (Fin V.rank) (w.adicCompletion D.host.E)) = a₀⁻¹ * b * U * (a₀⁻¹ * b)⁻¹ := by
      have h7 := key κ
      rw [← hx, proj_emb_self, eκ] at h7
      rw [e1, h7]
      group
    rw [← h6]
    exact h5
  let s : GL (Fin V.rank) (w.adicCompletion D.host.E) := ⟨c • 1, c⁻¹ • 1,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, Matrix.one_mul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, Matrix.one_mul]⟩
  have hsc : ∀ x, x * s = s * x := fun x => Units.ext (by
    show x.1 * (c • 1) = (c • 1) * x.1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
  have hf : IsFrameAt w (frameLat V) (b * s) := fun y => by
    have e : (b * s).1 *ᵥ y = a₀.1 *ᵥ ((a₀⁻¹ * b).1 *ᵥ (c • y)) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul, ← Matrix.mulVec_mulVec]
      congr 1
      show (c • (1 : Matrix _ _ _)) *ᵥ y = _
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [e, ← ha₀]
    exact hcz y
  refine ⟨b * s * Dv.P, (InertChart.isFrameAt_mul hf Dv.Pint).1, fun κ => ?_⟩
  rw [key]
  calc (b * s * Dv.P)⁻¹ * (b * (Dv.P * Dv.loc κ * Dv.P⁻¹) * b⁻¹) * (b * s * Dv.P)
      = Dv.P⁻¹ * s⁻¹ * ((Dv.P * Dv.loc κ * Dv.P⁻¹) * s) * Dv.P := by group
    _ = Dv.loc κ := by rw [hsc]; group
end GlobalTheory.InertEigSat
