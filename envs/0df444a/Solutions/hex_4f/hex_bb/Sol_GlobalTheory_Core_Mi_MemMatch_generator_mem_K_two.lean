-- Prove2me | solution 1 for GlobalTheory.Core.Mi.MemMatch.generator_mem_K_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:58.84623+00:00
-- url     : https://prove2.me/submissions/cf255958-823c-4cac-bb09-88603f9c1dee

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BesselCompatibility
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_81.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevelStatement
import Definitions.hex_5c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelFinitePartFrameActionMatrixStatement
import Definitions.hex_03.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelSubgroupConjFiniteMovesFrame
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_5f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateSymmetricUnipotentPatternStatement
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceReductionsConjOfNestedFrameStabilisersStatement
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReductionIffPatternStatement
import Definitions.hex_78.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReductionUniqueOfMaximalStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelZeroTypeFrameLocalityStatement
import Definitions.hex_4c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecompositionStatement
import Definitions.hex_b6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffTypePinnedLocalGroups
import Theorems.hex_ca.hex_6e.Thm_GlobalTheory_Core_Mi_MemMatch_st_of_levS
import Theorems.hex_56.hex_07.Thm_GlobalTheory_Core_Mi_MemMatch_local_gen
import Theorems.hex_ee.hex_d7.Thm_GlobalTheory_Core_Mi_MemMatch_eq_of_lev_eq
import Theorems.hex_ae.hex_60.Thm_GlobalTheory_Core_Mi_MemMatch_iotaX_conj
import Theorems.hex_17.hex_7d.Thm_GlobalTheory_Core_Mi_MemMatch_flag_mem_K_two
import Theorems.hex_d0.hex_7a.Thm_GlobalTheory_Core_Mi_MemMatch_column_mem_K_two
import Theorems.hex_6c.hex_91.Thm_GlobalTheory_Core_Mi_MemMatch_block_frame_conjugation_identity
import Theorems.hex_5e.hex_89.Thm_GlobalTheory_Core_Mi_MemMatch_conj_central_mul_cancel
import Theorems.hex_74.hex_52.Thm_GlobalTheory_Core_Mi_MemMatch_mul_aux
import Theorems.hex_8b.hex_bc.Thm_GlobalTheory_Core_Mi_MemMatch_conj_mul_distrib
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_03.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_block_frame_conjugation_identity
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_0d.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx5_block_frame_conjugation_identity
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_88.hex_ce.Thm_GlobalTheory_MixPer_witt_anisotropic_group_normalizes_flag_unipotent
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_12.hex_25.Thm_GlobalTheory_TwoStepUnipotent_mul_aux
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.MemMatch
namespace GlobalTheory.Core.Mi.MemMatch
theorem _root_.solution {D : D7} {u : D.what₂.Word} {F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u} (S : STrue D F₀) (d : GlobalTheory.SeeSaw.Dat D u)
    (τ : ∀ j h, Matrix (Fin (d.bes j 0 h).L.rank) (Fin d.Lz.rank) D.host.E) (cG) (G : ∀ PP : d.c.Pg, GlobalTheory.LocMod.GAt d τ PP.1)
    (h0 : 0 + 2 * D.R.rS + 2 = D.R.m) (hE : IdE S.X) (hB : d.Base)
    (hG : GlobalTheory.LocMod.PinGBy G cG) (hX : LevX (F₀ u) d h0) (B : SBes S.X S.inst u d.c.ψ (D.sp.X 0))
    (hBl : B.lev = d.B 0 D.R.rS h0) (hA : B.Adapted (S.tr u).wt) (a₀ : GA D (D.sp.X 0)) (ha₀ : IsTransportAdelicCorrection (S.tr u) a₀)
    (a : GA D (D.sp.X 0)) (haz : a ∈ Subgroup.center (GA D (D.sp.X 0)))
    (t₀ : GA D (D.sp.Y 0)) (ht₀ : t₀ = d.t 0) (t : GA D (D.sp.Y 0)) (ht' : t = ((iotaX S.X S.inst).symm (1, S.X.xu u))⁻¹ * embA B.d B.o (a₀ * a) * t₀)
    (hmove : ∀ y ∈ GfC (D.sp.Y 0), finE (D.sp.Y 0) y ∈ St d.bot.β → (iotaX S.X S.inst (t * y * t⁻¹)).2 ∈ S.X.B.I.Kset)
    (hr : D.R.r ≤ (D.sp.Y 0).rank) (PP : d.c.Pg) (g : GL (Fin D.R.r) (kP PP.1)) (hg : ∃ x, (G PP).Red x g) :
    ∃ y ∈ GfC (D.sp.Y 0), finE (D.sp.Y 0) y ∈ St d.bot.β ∧ upperLeftBlock hr (redFn d.bot.β PP.1 (finE (D.sp.Y 0) y)) = g ∧
      (iotaX S.X S.inst (t * y * t⁻¹)).2 ∈ S.X.K2 := by
  obtain ⟨eN, eA⟩ := eq_of_lev_eq hBl
  have H : ∃ n : GA D (D.sp.Y 0), n ∈ flagN B.d ∧ ∃ h ∈ GfC (D.sp.X 0), t₀⁻¹ * n * t₀ ∈ levS (D.sp.Y 0) d.bot.β d.bot.L ∧
      t₀⁻¹ * embA B.d B.o h * t₀ ∈ levS (D.sp.Y 0) d.bot.β d.bot.L ∧
      upperLeftBlock hr (redFn d.bot.β PP.1 (finE (D.sp.Y 0) (t₀⁻¹ * (n * embA B.d B.o h) * t₀))) = g := by
    rw [eN, eA]
    subst ht₀
    exact local_gen d τ cG G hB hG h0 hr PP g hg
  obtain ⟨n, hnB, h, hh, l1, l2, hg'⟩ := H
  have k2 := column_mem_K_two S d h0 hE hX B hA ha₀ hh (by rw [eA] at l2; subst ht₀; exact l2)
  have s1 := st_of_levS l1
  have s2 := st_of_levS l2
  have c1 : t * (t₀⁻¹ * n * t₀) * t⁻¹ = ((iotaX S.X S.inst).symm (1, S.X.xu u))⁻¹ *
      (embA B.d B.o (a₀ * a) * n * (embA B.d B.o (a₀ * a))⁻¹) * (iotaX S.X S.inst).symm (1, S.X.xu u) := by
    rw [ht']; exact block_frame_conjugation_identity _ _ _ _
  have c2 : t * (t₀⁻¹ * embA B.d B.o h * t₀) * t⁻¹ = ((iotaX S.X S.inst).symm (1, S.X.xu u))⁻¹ *
      embA B.d B.o (a₀ * h * a₀⁻¹) * (iotaX S.X S.inst).symm (1, S.X.xu u) := by
    rw [← conj_central_mul_cancel a₀ a h haz, map_mul (embA B.d B.o) _ (a₀ * a)⁻¹, map_mul (embA B.d B.o) (a₀ * a) h, map_inv, ht']
    exact block_frame_conjugation_identity _ _ _ _
  have k1 : (iotaX S.X S.inst (t * (t₀⁻¹ * n * t₀) * t⁻¹)).2 ∈ S.X.K2 := by
    have := hmove _ s1.1 s1.2
    rw [c1, iotaX_conj] at this ⊢
    exact flag_mem_K_two B (GlobalTheory.MixPer.witt_anisotropic_group_normalizes_flag_unipotent D _ _ _ B.d n hnB (B.o.emb (a₀ * a, 1))) this
  have k2' : (iotaX S.X S.inst (t * (t₀⁻¹ * embA B.d B.o h * t₀) * t⁻¹)).2 ∈ S.X.K2 := by
    rw [c2, iotaX_conj]; exact k2
  have e3 : t₀⁻¹ * (n * embA B.d B.o h) * t₀ = (t₀⁻¹ * n * t₀) * (t₀⁻¹ * embA B.d B.o h * t₀) := mul_aux _ _ _
  refine ⟨_, ?_, ?_, hg', ?_⟩
  · rw [e3]; exact mul_mem s1.1 s2.1
  · rw [e3, map_mul]; exact mul_mem s1.2 s2.2
  · rw [e3, conj_mul_distrib, map_mul]
    exact S.Y.hK.2.1 _ k1 _ k2'
end GlobalTheory.Core.Mi.MemMatch
