-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.second_hypothesis_of_lifting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:24:40.144917+00:00
-- url     : https://prove2.me/submissions/06dbae0a-e777-4bdf-83d2-51f759f1b481

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_39.hex_99.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_jnt_nums__c9784620d16b
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (Cn C x : ℝ)
    (T : Formalism.MainNotions.TaylorLogMetric.Tor D) (e : Formalism.MainNotions.TaylorLogMetric.FamE D) (hth : Formalism.MainNotions.TaylorLogMetric.th22 D T C e)
    (hfree : ThFree D) (hl : ThLinkLe D T e) :
    Formalism.MainNotions.flipTwoThree.adm2 D Cn (C * (1 + Cn)) x := by
  intro u b Lr b' Sc eta hN i hi
  obtain ⟨-, hlx, hlv, hd1, -⟩ := jnt_nums' D _ _ _ Cn x b Lr b' Sc eta hN
  refine ⟨hfree u i hi, ?_⟩
  obtain ⟨L, L', hAdm, M, hM, hD, hC, hle⟩ := hl u i hi
  refine le_trans hle ?_
  have h1 := hth.2.1 ((1 + Cn) * Lr) (by linarith) (D.R.N i) (D.R.N (i + 1)) L L' hAdm M hD hC
  calc _ ≤ C * (Formalism.MainNotions.TaylorLogMetric.fF D : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * ((1 + Cn) * Lr) := h1
    _ = C * (1 + Cn) * D.R.f * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * Lr := by
      unfold Formalism.MainNotions.TaylorLogMetric.fF; ring
end _root_.Formalism.MainNotions.flipTwoThree
end Formalism.MainNotions.GlobalTheoryTheory
