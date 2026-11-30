-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frameRealF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:32.634506+00:00
-- url     : https://prove2.me/submissions/92995fe1-59cd-476d-9200-e7d73142d76c

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_bb.hex_34.Thm_Formalism_MainNotions_Lnk_frameReal_at_of
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cabs CH : ℝ) (lD : LinkDIV Fm Cabs CH) (lI : LinkIRR Fm)
    (hNF : NuFullF Fm) (hRk : J.MuRank Fm) (hM : MatRealF Fm CH) : FrameRealF Fm CH := by
  obtain ⟨C, a0, lD⟩ := lD
  obtain ⟨a1, lI⟩ := lI
  obtain ⟨a2, hNF⟩ := hNF
  obtain ⟨a3, hRk⟩ := hRk
  obtain ⟨a4, hM⟩ := hM
  refine ⟨1 + |a0| + |a1| + |a2| + |a3| + |a4|, fun x hx => ?_⟩
  have b0 := abs_nonneg a0
  have b1 := abs_nonneg a1
  have b2 := abs_nonneg a2
  have b3 := abs_nonneg a3
  have b4 := abs_nonneg a4
  have hx0 : 0 < x := by linarith
  have e0 : x ≥ a0 := by linarith [le_abs_self a0]
  have e1 : x ≥ a1 := by linarith [le_abs_self a1]
  have e2 : x ≥ a2 := by linarith [le_abs_self a2]
  have e3 : x ≥ a3 := by linarith [le_abs_self a3]
  have e4 : x ≥ a4 := by linarith [le_abs_self a4]
  obtain ⟨de, eB, d0, d4, f0, f4, hnum, hR⟩ := hM x e4
  refine ⟨de, eB, d0, d4, f0, f4, hnum, fun i => ?_⟩
  obtain ⟨hOne, -, -, -, hRR, hht, -⟩ := lD x e0 i
  have hlt : (Fm.D x i).what₂.delp < 1 := by
    have h1 := (lI x e1 i).2
    have h2 := Real.exp_lt_exp.mpr (show -(x ^ (Fm.ez / 7)) < 0 by
      have := Real.rpow_pos_of_pos hx0 (Fm.ez / 7); linarith)
    rw [Real.exp_zero] at h2
    linarith
  exact frameReal_at_of (Fm.D x i) _ de eB hRR (hNF x e2 i) (hRk x e3 i) hOne hht (lI x e1 i).1 hlt (hR i)
end Formalism.MainNotions.Lnk
