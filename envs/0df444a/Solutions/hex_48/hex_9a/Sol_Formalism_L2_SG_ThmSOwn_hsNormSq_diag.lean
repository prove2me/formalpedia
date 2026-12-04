-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.hsNormSq_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:54:33.200242+00:00
-- url     : https://prove2.me/submissions/e48eb293-d63b-44de-af8c-97d4ab9e2431

import Mathlib
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_dd.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfAll
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Theorems.hex_71.hex_e0.Thm_Formalism_L2_SG_ThmSOwn_conjE_Kmat
import Theorems.hex_23.hex_71.Thm_Formalism_L2_SG_ThmSOwn_conjE_id
import Theorems.hex_42.hex_f3.Thm_Formalism_L2_SG_ThmSOwn_hsNormSq_conjE
import Theorems.hex_67.hex_51.Thm_Formalism_L2_SG_ThmSOwn_hsEmb_tsum
import Theorems.hex_b9.hex_b0.Thm_Formalism_L2_SG_ThmSOwn_hsNormSq_tr
import Theorems.hex_4e.hex_b1.Thm_Formalism_L2_SG_ThmSOwn_tr_id
import Theorems.hex_99.hex_9b.Thm_Formalism_L2_SG_ThmSOwn_tr_sub
import Theorems.hex_4d.hex_6c.Thm_Formalism_L2_SG_ThmSOwn_conjE_Kpp
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_1c.hex_00.Thm_Formalism_HermitianLattices_Ext_L3_BoxSum_tsum_eq
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_f0.hex_a9.Thm_Formalism_L2_SG_PackageTie_K_eq_parts
import Theorems.hex_a2.hex_f8.Thm_Formalism_L2_SG_Pf_Vanish2_tr_sub
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_SG_Pf_dimTie
import Theorems.hex_42.hex_3e.Thm_Formalism_L2_SG_Pf_kmat_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} (hI : SIso D.s (sOf hF))
include hI
namespace Formalism.L2.SG.ThmSOwn
theorem _root_.solution {u : D.what₂.Word}
    (hE : Formalism.L2.SG.TermOp.KExpansion (X.Fu u) (X.Fu u) (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) Y.hK (Y.Dt u) (Y.Dt u))
    (hA : (Y.tO u u).AbsConv) (hId : (Y.tO u u).IdDegenerate) :
    hsNormSq (Kmat D.s u u - AdmissibleBoundsFromSource.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u)) =
      ‖(Y.tO u u).K0 - Formalism.L2.SG.RowsConc.oneC X Y u‖ ^ 2 := by
  obtain ⟨K, hsum, hK⟩ := hE
  have hKm := Formalism.L2.SG.Pf.kmat_eq hF (Formalism.L2.SG.Pf.dimTie X u) (Formalism.L2.SG.Pf.dimTie X u) K hK
  have := finiteDimensional_colT (hF.shBij u)
  have hs : ∀ S : Set (TT Y u u), Summable (S.indicator (Y.tO u u).op) := fun S =>
    Summable.of_norm_bounded hA.1 fun t => by
      by_cases h : t ∈ S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  have hKK : (Y.tO u u).K = Formalism.L2.SG.PackageTie.hsEmb K :=
    (hsum.map (Formalism.L2.SG.PackageTie.hsEmb (Wq := CM (Y.cs u)) (Wp := CM (Y.cs u)))
      (LinearMap.continuous_of_finiteDimensional _)).tsum_eq
  set P := ∑' s, (Y.tO u u).degSet.indicator (aM Y u u) s with hPdef
  have hconj : conjE hI u u (Kmat D.s u u - AdmissibleBoundsFromSource.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u)) =
      tr (hF.shBij u) (hF.shBij u) (K - P - ContinuousLinearMap.id ℂ (CM (Y.cs u))) := by
    rw [map_sub, map_sub, conjE_Kmat, conjE_Kpp hI hA, conjE_id, hKm]
    exact (show tr (hF.shBij u) (hF.shBij u) (K - P - ContinuousLinearMap.id ℂ (CM (Y.cs u))) =
      tr (hF.shBij u) (hF.shBij u) K - tr (hF.shBij u) (hF.shBij u) P - ContinuousLinearMap.id ℂ _ by
        rw [tr_sub hF, tr_sub hF, tr_id hF u]).symm
  have hP : Formalism.L2.SG.PackageTie.hsEmb P = (Y.tO u u).part (Y.tO u u).degSet := hsEmb_tsum hF hA _
  have hemb : Formalism.L2.SG.PackageTie.hsEmb (K - P - ContinuousLinearMap.id ℂ (CM (Y.cs u))) =
      (Y.tO u u).K0 - Formalism.L2.SG.RowsConc.oneC X Y u := by
    rw [map_sub, map_sub, hP, ← hKK, Formalism.L2.SG.PackageTie.K_eq_parts hs hId]
    unfold Formalism.FourierDecayAlt.PB.Terms.K0 Formalism.L2.SG.RowsConc.oneC
    abel
  calc hsNormSq (Kmat D.s u u - AdmissibleBoundsFromSource.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u))
      = hsNormSq (conjE hI u u (Kmat D.s u u - AdmissibleBoundsFromSource.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u))) :=
        (hsNormSq_conjE hI u u _).symm
    _ = hsNormSq (tr (hF.shBij u) (hF.shBij u) (K - P - ContinuousLinearMap.id ℂ (CM (Y.cs u)))) :=
        congrArg hsNormSq hconj
    _ = _ := (hsNormSq_tr hF _).trans (congrArg (fun z => ‖z‖ ^ 2) hemb)
end Formalism.L2.SG.ThmSOwn
