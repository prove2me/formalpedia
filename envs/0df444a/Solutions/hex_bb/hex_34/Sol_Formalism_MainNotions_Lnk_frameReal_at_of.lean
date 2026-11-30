-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frameReal_at_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:59.495662+00:00
-- url     : https://prove2.me/submissions/5c85ba95-a863-4f41-b7eb-122244389ff0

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
import Theorems.hex_61.hex_5f.Thm_Formalism_MainNotions_Lnk_rank_eq_card
import Theorems.hex_28.hex_fc.Thm_Formalism_MainNotions_Lnk_cc_full
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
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
theorem _root_.solution (D : D7) (sg de eB : ℝ) (hRR : D.RRFull) (hNu : D.NuFull)
    (hrk : ∀ u, 0 < (D.div.Nu u).rank) (hOne : D.div.OneMapIntoCC)
    (hht : ∀ u, D.div.Bk u ≠ 0 →
      htMap (D.div.Nu u).b (D.div.Nu u).X D.div.RR.dualB D.div.RR.dualX (D.div.Bk u) ≤ D.div.h u)
    (hd0 : 0 ≤ D.what₂.delp) (hd1 : D.what₂.delp < 1) (hM : MatReal_at D sg de eB) : FrameReal_at D sg de eB := by
  obtain ⟨κ₁, i1, i2, v, Y, Y', Ball, γ, ιf, i3, i4, Bf, Vr, η0, η1, e0, hY, hY', hcard, hblock, hrest⟩ := hM
  have hsum : 0 < ∑ u, Fintype.card (D.div.Nu u).ι :=
    Finset.sum_pos (fun u _ => by rw [← rank_eq_card (D.div.Nu u) (hNu u).2]; exact hrk u) Finset.univ_nonempty
  exact ⟨κ₁, i1, i2, v, Y, Y', Ball, γ, ιf, i3, i4, Bf, Vr, η0, η1, e0,
    ⟨Formalism.HN.DualPolygon.dualFrame_unit D.div.RR.X D.div_good.1, D.div_good.2, hY, hY', (cc_full D hRR).1, (cc_full D hRR).2,
      fun u => (hNu u).1, fun u => (hNu u).2, hsum, hOne, hht, hd0, hd1, hcard, hblock⟩, hrest⟩
end Formalism.MainNotions.Lnk
