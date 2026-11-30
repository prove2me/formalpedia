-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.largeX_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:17.981197+00:00
-- url     : https://prove2.me/submissions/0900f796-6ee6-4472-a949-713b8dee6b7f

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_06.hex_65.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_ev_exp
import Theorems.hex_e1.hex_35.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_ev_log
import Theorems.hex_6e.hex_98.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_ev_rpow_ge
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
variable (D : D7) (s : Scale)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (ε c Cd CL : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, LargeX x ε c Cd CL := by
  have hA := ev_log (4 * Cd + 3 * Real.log 2) (3 + 3 * CL) ((1 : ℝ) / 2 + ε) (by linarith)
  have hB := ev_exp 8 5 (ε / 8) c (by norm_num) (by linarith) hc
  have hC := ev_exp 48 5 (ε / 4) 1 (by norm_num) (by linarith) one_pos
  have hD := ev_rpow_ge 2 (3 * ε / 4) (by linarith)
  have hE := ev_rpow_ge 26 (3 * ε / 8) (by linarith)
  filter_upwards [hA, hB, hC, hD, hE, Filter.eventually_ge_atTop 3] with x h1 h2 h3 h4 h5 h6
  have h5r : ((5 : ℝ)) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h5r, Real.rpow_natCast] at h2 h3
  refine ⟨h6, ?_, h2, h3, h4, h5⟩
  have hx0 : 0 < x := by linarith
  have hl : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) hx0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  unfold ThickSetMeanBounds.moveCost
  nlinarith
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
