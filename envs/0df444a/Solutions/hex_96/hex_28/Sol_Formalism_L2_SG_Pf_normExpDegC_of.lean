-- Prove2me | solution 1 for Formalism.L2.SG.Pf.normExpDegC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:18:22.670335+00:00
-- url     : https://prove2.me/submissions/e251ebb4-ba7b-441f-939a-d9883fbc6663

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_5d.hex_5b.Thm_Formalism_L2_SG_NormCut_adm_norm_of_fixed_frames
import Theorems.hex_31.hex_41.Thm_Formalism_L2_SG_NormCut_adm_parity_of_norm
import Theorems.hex_44.hex_3d.Thm_Formalism_L2_SG_NormCut_chiNIndep_of_lat
import Theorems.hex_97.hex_48.Thm_Formalism_L2_SG_NormCut_colPhase_of
import Theorems.hex_8e.hex_18.Thm_Formalism_L2_SG_NormCut_gamma_product_sum_holds
import Theorems.hex_c8.hex_a4.Thm_Formalism_L2_SG_NormCut_leviCols_of
import Theorems.hex_2f.hex_96.Thm_Formalism_L2_SG_NormCut_normExpansionOn_tOf
import Theorems.hex_3f.hex_64.Thm_Formalism_L2_SG_NormCut_phaseAt_of
import Theorems.hex_a6.hex_c9.Thm_Formalism_L2_SG_NormCut_psi_natural_equiv_holds
import Theorems.hex_4d.hex_c2.Thm_Formalism_L2_SG_Pf_colLatK
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_f6.hex_b0.Thm_Formalism_L2_SG_Pf_modGAt
import Theorems.hex_c0.hex_90.Thm_Formalism_L2_SG_Pf_termK
import Theorems.hex_1c.hex_21.Thm_Formalism_L2_SG_RowsConc_absConvTied_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqCut
open Formalism.L2.SG.NormCut
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hHS : HSBlocks) (hFo : FoldOKC) (hO : OOIntAllC) (hA : AbsConvC) (hAW : AmpWellDefC)
    (hOF : OOFundIndepC) (hB : ChiNBiC) (hF : ColFreeC) (hLA : DegLeftActC) (hRA : DegRightActC) : NormExpDegC := by
  intro D X Y u hT
  have f1 := hFo D X Y u hT.1 hT.2.2.2.2.1
  have hFE := Formalism.L2.SG.Pf.fundExistsC_holds D X Y u u
  have hOO := hO D X Y u u f1 f1 hFE
  have hAbs := absConvTied_of_full hFo Formalism.L2.SG.Pf.fundExistsC_holds hO hA D X Y u u hT
  have hAW' := hAW D X Y u u hOO
  have hOF' := hOF D X Y u u hFE hOO
  have hL : ColLatK (Y.cs u) := Formalism.L2.SG.Pf.colLatK (X := X) (cs := Y.cs u)
  have hK : TermK (X.Fu u) (X.Fu u) (Y.cs u) (Y.cs u) :=
    Formalism.L2.SG.Pf.termK (X := X) (cs := Y.cs u) (cs' := Y.cs u)
  have hN : AdmN (X.Fu u) (X.Fu u) (Y.cs u) (Y.cs u) :=
    adm_norm_of_fixed_frames (cs := Y.cs u) (cs' := Y.cs u) (Full.frameTie (X := X) u u) hK (Formalism.L2.SG.Pf.modGAt (X := X))
  have hPar : AdmPar (X.Fu u) (X.Fu u) (Y.cs u) (Y.cs u) := adm_parity_of_norm (cs := Y.cs u) (cs' := Y.cs u) hK hN
  exact normExpansionOn_tOf (X.Fu u) (X.Fu u) Y.TR (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) hHS gamma_product_sum_holds
    psi_natural_equiv_holds _ hAbs (chiNIndep_of_lat (Y.cs u) (Y.cs u) (hB D X) hL hL)
    (scOf Y.TR (Y.cs u)) (scOf Y.TR (Y.cs u))
    (colPhase_of Y.TR (Y.cs u) (Y.cs u) (leviCols_of (TR := Y.TR) (cs := Y.cs u) (cs' := Y.cs u) hL hL hPar)
      (phaseAt_of (TR := Y.TR) (cs := Y.cs u) (cs' := Y.cs u) hL hL hPar hN))
    (Aset Y.TR (Y.cs u)) (Aset Y.TR (Y.cs u)) (hF D X Y u hT) (hF D X Y u hT)
    (Formalism.L2.SG.Pf.SatGram.satGram_of Y.TR (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) _ _ _ (hLA D X Y u hT hOO hAW' hOF')
      (hRA D X Y u hT hOO hAW' hOF'))
end Formalism.L2.SG.Pf
