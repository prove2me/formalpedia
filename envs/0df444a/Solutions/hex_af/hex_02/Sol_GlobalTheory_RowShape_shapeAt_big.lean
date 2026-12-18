-- Prove2me | solution 1 for GlobalTheory.RowShape.shapeAt_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:58:26.800023+00:00
-- url     : https://prove2.me/submissions/68d232fc-bd41-46d5-8d6b-7da9fc2f2dca

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_cc.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowZeroBasePointCarriesLatticeStatement
import Definitions.hex_20.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumBasePointMovesRowLatticesStatement
import Definitions.hex_e1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosNormLineSelfDualAndTopLatticeSplitsStatement
import Definitions.hex_3b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegLineLatticeAndBesselCoreLatticeSelfDualSplitStatement
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualGridRowMovedLatticeLargeDepthStatement
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowMovedLatticeSplitsBesselLargeDepthStatement
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowMovedLatticeSplitsJacobiLargeDepthStatement
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFlagCharacterPrimitiveRowTestMovedLatticeStatement
import Definitions.hex_9f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiFlagCharPrimitiveMovedLatticeLargeDepthStatement
import Definitions.hex_ae.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToJacobiBasePointCarriesRowLatticeLinesStatement
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselCarriesFlagLinesRowPeriodSuccStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLastVectorMemHomLatticeIffIntegralStatement
import Definitions.hex_c6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawLineMapKeepsLatticesLargeDepthStatement
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowCharsUnramifiedOffTensorPlacesStatement
import Definitions.hex_d6.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowLatticesGoodPositionLargeDepth
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d5.hex_4a.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_big_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_4f.hex_b3.Thm_Formalism_MainNotions_RadialRules_big_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1a.hex_98.Thm_GlobalTheory_BigTop_EvPt_and
import Theorems.hex_67.hex_ea.Thm_GlobalTheory_BigTop_Fun_Lf_and
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_BlockComplement_AE_and
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_91.hex_8a.Thm_GlobalTheory_Core_Rk_Pts_EvAll_and
import Theorems.hex_90.hex_1b.Thm_GlobalTheory_Core_Rk_Row_and
import Theorems.hex_f8.hex_bd.Thm_GlobalTheory_FinPl_Model_tame
import Theorems.hex_ad.hex_d1.Thm_GlobalTheory_FinPl_TamePlaces_tame
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_RowClaim_Big_and
import Theorems.hex_04.hex_38.Thm_GlobalTheory_RowColsBF_cols
import Theorems.hex_5e.hex_13.Thm_GlobalTheory_RowReal_big_mono
import Theorems.hex_e6.hex_84.Thm_GlobalTheory_T_besselFlag_character_primitive_rowTest_movedLattice
import Theorems.hex_dc.hex_23.Thm_GlobalTheory_T_besselLastVector_mem_homLattice_iff_integral
import Theorems.hex_6b.hex_71.Thm_GlobalTheory_T_besselToJacobi_basePoint_carries_row_lattice_lines
import Theorems.hex_20.hex_76.Thm_GlobalTheory_T_gridRowMovedLattice_splits_bessel_largeDepth
import Theorems.hex_9a.hex_16.Thm_GlobalTheory_T_gridRowMovedLattice_splits_jacobi_largeDepth
import Theorems.hex_17.hex_ed.Thm_GlobalTheory_T_gridRow_zero_basePoint_carriesLattice
import Theorems.hex_d2.hex_e4.Thm_GlobalTheory_T_isSelfDual_gridRowMovedLattice_largeDepth
import Theorems.hex_d2.hex_6f.Thm_GlobalTheory_T_jacobiFlagChar_primitive_movedLattice_largeDepth
import Theorems.hex_79.hex_1d.Thm_GlobalTheory_T_jacobiToBessel_carries_flagLines_rowPeriod_succ
import Theorems.hex_71.hex_f2.Thm_GlobalTheory_T_lastRowChars_unramified_off_tensorPlaces
import Theorems.hex_96.hex_d7.Thm_GlobalTheory_T_lastSeesawLineMap_keeps_lattices_largeDepth
import Theorems.hex_b6.hex_8e.Thm_GlobalTheory_T_negLineLattice_and_besselCoreLattice_selfDual_split
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_T_posNormLine_selfDual_and_topLattice_splits
import Theorems.hex_32.hex_96.Thm_GlobalTheory_T_vacuum_base_point_moves_row_lattices
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowShape
set_option maxHeartbeats 800000
namespace GlobalTheory.RowShape
theorem _root_.solution : Big fun ch => ShapeAt ch := by
  refine big_mono (fun {D} {Γ} _ _ {Pl0 T} {A} {Ks} _ _ _ {R} ch h => ?_)
    ((((((((((((((GlobalTheory.T.gridRow_zero_basePoint_carriesLattice).and GlobalTheory.T.vacuum_base_point_moves_row_lattices).and GlobalTheory.T.posNormLine_selfDual_and_topLattice_splits).and GlobalTheory.T.negLineLattice_and_besselCoreLattice_selfDual_split).and GlobalTheory.T.isSelfDual_gridRowMovedLattice_largeDepth).and GlobalTheory.T.gridRowMovedLattice_splits_bessel_largeDepth).and GlobalTheory.T.gridRowMovedLattice_splits_jacobi_largeDepth).and GlobalTheory.T.besselFlag_character_primitive_rowTest_movedLattice).and GlobalTheory.T.jacobiFlagChar_primitive_movedLattice_largeDepth).and
      GlobalTheory.T.besselToJacobi_basePoint_carries_row_lattice_lines).and GlobalTheory.T.jacobiToBessel_carries_flagLines_rowPeriod_succ).and GlobalTheory.T.besselLastVector_mem_homLattice_iff_integral).and GlobalTheory.T.lastSeesawLineMap_keeps_lattices_largeDepth).and GlobalTheory.T.lastRowChars_unramified_off_tensorPlaces)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmv0, hmvS⟩, htop⟩, hcore⟩, hsd⟩, hmB⟩, hmJ⟩, hpB⟩, hpJ⟩, hcBF⟩, hcFB⟩, hlast⟩, hkap⟩, hun⟩ := h
  have hmv : ∀ (t : T) (b : Pts ch.G), IsBase t ch.S.B b → ∀ j, j ≤ D.R.m → GlobalTheory.FinPl.Moves _ (b j) (ch.G.Λ (.grid D.R.m j)) (GlobalTheory.RowShape.rowN ch.G j) fun _ => True := fun t b hb j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hmv0 t b hb
    · exact hmvS t b hb j hj0 hj
  have hX : ∀ k, k ≤ D.R.m → IsSelfDualC (ch.G.V (.top k)) (ch.G.Λ (.top k)) := fun k hk =>
    (ch.G.isV (X := .top k) (by show k ≤ D.R.m; omega) (fun _ e => Node.noConfusion e)).sd
  refine ⟨GlobalTheory.RowShape.rowN ch.G, GlobalTheory.RowShape.coreL ch.G, GlobalTheory.RowShape.lineL D, GlobalTheory.RowShape.topL D, hmv, htop.1, htop.2,
    fun t M hM j σ hj vN v => ?_⟩
  obtain ⟨hLL, hN0, hO⟩ := hcore j σ hj
  refine ⟨hLL, hO v, ?_, ?_, ?_, ?_⟩
  · exact
      { tame := GlobalTheory.FinPl.TamePlaces.tame D v
        sdV := hsd j (by omega)
        sdV₀ := hN0
        sdW := hsd (j + 1) (by omega)
        sdW₀ := hX (j + 1) (by omega)
        monoV := hmB j σ hj v
        monoW := hmJ (j + 1) (by omega) σ (by omega) v
        prim := hpB j σ hj v
        cols := hcBF j σ hj v
        last := fun hσ a ha => hlast j σ hj v hσ a ha }
  · intro i hi hi'
    subst hi
    exact
      { tame := GlobalTheory.FinPl.TamePlaces.tame D v
        sdV := hsd i (by omega)
        sdV₀ := hX i (by omega)
        sdW := hsd (i + 1) (by omega)
        sdW₀ := hN0
        monoV := hmJ i (by omega) (σ + 1) (by omega) v
        monoW := hmB (i + 1) σ (by omega) v
        prim := hpJ i (by omega) (σ + 1) (by omega) v
        cols := hcFB i σ hi' v }
  · intro hσ w hw
    subst hσ
    exact hkap j (by omega) v w hw
  · exact fun hoff i hi => hun t v hoff i hi
end GlobalTheory.RowShape
