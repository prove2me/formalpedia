-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaContraction.contr_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:16.915569+00:00
-- url     : https://prove2.me/submissions/924b8dcc-c541-4942-be0e-0cc95eb31fb0

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_49.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIwahoriContractionHolds
import Definitions.hex_c2.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriContraction
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_50.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaGLMemIwGL
import Theorems.hex_5e.hex_7d.Thm_GlobalTheory_CompanionTheory_ThetaContraction_contraction
import Theorems.hex_c3.hex_19.Thm_GlobalTheory_CompanionTheory_ThetaContraction_thetaGL_mem_iwGL
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f8.hex_bc.Thm_GlobalTheory_CompanionTheory_IwContract_contraction
import Theorems.hex_c4.hex_c4.Thm_GlobalTheory_CompanionTheory_IwContract_mem_iwahori_iff
import Theorems.hex_79.hex_84.Thm_GlobalTheory_CompanionTheory_IwEntries_rel_lt_one_iff
import Theorems.hex_6d.hex_4c.Thm_GlobalTheory_CompanionTheory_TfLoc_Iw_isCompact_iwahori
import Theorems.hex_b4.hex_20.Thm_GlobalTheory_CompanionTheory_TwContraction_contraction
import Theorems.hex_f6.hex_25.Thm_GlobalTheory_CompanionTheory_TwContraction_val_diag_of_mem_iwahori
import Theorems.hex_70.hex_26.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_ordL_of_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_Orb_SplitAt_isCompact_iwahori
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_48.hex_22.Thm_GlobalTheory_SmGL_IwahoriOnto_isCompact_iwahori
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f5.hex_6f.Thm_GlobalTheory_T_placeConjugation_properties_cmField
import Theorems.hex_54.hex_45.Thm_GlobalTheory_UnitLemma_ProdId_val_mul
import Theorems.hex_52.hex_46.Thm_GlobalTheory_UnitLemma_SgnProd_val_mul
import Theorems.hex_b4.hex_98.Thm_GlobalTheory_UnitLemma_Swap_val_mul
import Theorems.hex_e8.hex_05.Thm_GlobalTheory_UnitLemma_Unr_Dual_val_mul
import Theorems.hex_cc.hex_70.Thm_GlobalTheory_UnitLemma_Unr_IsUnrExt_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
open Matrix ValuativeRel
open GlobalTheory.CompanionTheory.TwContraction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaContraction
open NumberField IsDedekindDomain GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.ThetaContraction
theorem _root_.solution : PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw.P_contr_tw := by
  intro E _ _ _ hU w hw ϖ hϖ n y hy δ hδ
  obtain ⟨hcont, hcc, hcv, -⟩ := GlobalTheory.T.placeConjugation_properties_cmField E hU w
  have hθ : GlobalTheory.BCT.thL n w = GlobalTheory.CuspRep.thetaGL n (GlobalTheory.BCT.cj w) := if_neg hw
  have hEq : (ValuativeRel.valuation (w.adicCompletion E)).IsEquiv
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))) := by
    have : (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    exact ValuativeRel.isEquiv _ _
  have hvF : ∀ a, valuation (w.adicCompletion E) (GlobalTheory.BCT.cj w a) = valuation (w.adicCompletion E) a :=
    fun a => le_antisymm ((hEq _ _).2 (hcv a).le) ((hEq _ _).2 (hcv a).ge)
  have hIU : ((GlobalTheory.BCT.iwGL n w : Subgroup _) : Set (GlobalTheory.BCT.GLw n w)) =
      PositivityTheory.Rg.Tf.Loc.iwahori (m := n) (w.adicCompletion E) := by
    ext g
    exact (GlobalTheory.CompanionTheory.IwContract.mem_iwahori_iff).symm
  have hcpt : IsCompact (PositivityTheory.Rg.Tf.Loc.iwahori (m := n) (w.adicCompletion E)) := by
    rw [← hIU]
    exact GlobalTheory.SmGL.IwahoriOnto.isCompact_iwahori _ _
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.1
    ((Valuation.ne_zero_iff (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ)))).2 ϖ.ne_zero)
  have hu1 : Multiplicative.toAdd u = -1 := by
    have := hϖ.1
    rw [GlobalTheory.CompanionTheory.UnitaryCorrection.ordL_of_eq hu.symm] at this
    omega
  have hρ1 : valuation (w.adicCompletion E) (ϖ : w.adicCompletion E) < 1 := by
    refine (GlobalTheory.CompanionTheory.IwEntries.rel_lt_one_iff w _).2 ?_
    rw [← hu, ← WithZero.coe_one, WithZero.coe_lt_coe]
    change Multiplicative.toAdd u < 0
    omega
  have hunif : ∀ a : w.adicCompletion E, valuation (w.adicCompletion E) a < 1 →
      valuation (w.adicCompletion E) a ≤ valuation (w.adicCompletion E) (ϖ : w.adicCompletion E) := by
    intro a ha
    have ha' := (GlobalTheory.CompanionTheory.IwEntries.rel_lt_one_iff w a).1 ha
    refine (hEq _ _).2 ?_
    by_cases h0 : Valued.v a = 0
    · rw [h0]; exact zero_le'
    · obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.1 h0
      rw [← hb, ← WithZero.coe_one, WithZero.coe_lt_coe] at ha'
      rw [← hb, ← hu, WithZero.coe_le_coe]
      change Multiplicative.toAdd b < 0 at ha'
      change Multiplicative.toAdd b ≤ Multiplicative.toAdd u
      omega
  let e : Fin n → w.adicCompletion E := fun i => ((ϖ ^ y i : (w.adicCompletion E)ˣ) : w.adicCompletion E)
  have he : ∀ i, e i ≠ 0 := fun i => Units.ne_zero _
  have hc : ∀ i l, i < l → valuation (w.adicCompletion E) (e i) ≤
      valuation (w.adicCompletion E) (ϖ : w.adicCompletion E) * valuation (w.adicCompletion E) (e l) := by
    intro i l h
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y i - y l - 1 by have := hy h; omega)
    have hyi : y i = y l + ((b + 1 : ℕ) : ℤ) := by push_cast; omega
    have hei : e i = e l * (ϖ : w.adicCompletion E) ^ (b + 1) := by
      show ((ϖ ^ y i : (w.adicCompletion E)ˣ) : w.adicCompletion E) =
        ((ϖ ^ y l : (w.adicCompletion E)ˣ) : w.adicCompletion E) * _
      rw [hyi, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hei, map_mul, map_pow, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    calc valuation (w.adicCompletion E) (ϖ : w.adicCompletion E) ^ (b + 1)
        ≤ valuation (w.adicCompletion E) (ϖ : w.adicCompletion E) ^ 1 :=
          pow_le_pow_right_of_le_one' hρ1.le (Nat.succ_le_succ (Nat.zero_le b))
      _ = _ := pow_one _
  have hx : ((GlobalTheory.BCT.tdiag ϖ y : GlobalTheory.BCT.GLw n w) : Matrix (Fin n) (Fin n) (w.adicCompletion E)) =
      Matrix.diagonal e := by
    rw [GlobalTheory.BCT.tdiag, GlobalTheory.SmGL.val_diagT]
  have hδ' : δ ∈ PositivityTheory.Rg.Tf.Loc.iwDouble (w.adicCompletion E) (GlobalTheory.BCT.tdiag ϖ y) := by
    have h : ∃ x ∈ GlobalTheory.BCT.iwGL n w, ∃ z ∈ GlobalTheory.BCT.iwGL n w, δ = x * GlobalTheory.BCT.tdiag ϖ y * z := by
      by_contra h
      exact hδ (if_neg h)
    obtain ⟨a, ha, b, hb, e'⟩ := h
    exact ⟨a, by rw [← hIU]; exact ha, b, by rw [← hIU]; exact hb, e'⟩
  obtain ⟨m, hm, t, ht, hoff, h⟩ := contraction (GlobalTheory.BCT.iwGL n w) hIU hcpt (GlobalTheory.BCT.cj w) hcc hvF hcont
    (fun g hg => thetaGL_mem_iwGL _ hcv n g hg) _ hρ1 hunif e he hc _ hx δ hδ'
  refine ⟨m, by rw [← SetLike.mem_coe, hIU]; exact hm, t, ⟨hoff, fun i => ?_⟩, by rw [hθ]; exact h⟩
  exact hEq.eq_one_iff_eq_one.1 (val_diag_of_mem_iwahori ht i)
end GlobalTheory.CompanionTheory.ThetaContraction
