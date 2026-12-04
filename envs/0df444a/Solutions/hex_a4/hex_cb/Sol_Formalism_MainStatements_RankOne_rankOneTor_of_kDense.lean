-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.rankOneTor_of_kDense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:32:50.450705+00:00
-- url     : https://prove2.me/submissions/f15612dd-25d4-45e9-a7bc-7291f767c980

import Definitions.hex_12.hex_09.Def_CompanionTheory_AutomorphicTheory_RankOneTori_Factor
import Definitions.hex_44.hex_e3.Def_CompanionTheory_AutomorphicTheory_RankOneTori_BeRankScale
import Definitions.hex_17.hex_4c.Def_CompanionTheory_AutomorphicTheory_RankOneTori_NzTranslate
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_bb.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OneBesselTor
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
import Definitions.hex_f4.hex_bb.Def_CompanionTheory_AutomorphicTheory_RankOneTori_FrameBesselBoundOfLargeConstants
import Theorems.hex_7e.hex_fc.Thm_Formalism_MainStatements_RankOne_gap_arith
import Theorems.hex_36.hex_8e.Thm_Formalism_MainStatements_RankOne_rankOne_core
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.FourierDecayAlt Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.L2.SG.Pf.OBT Formalism.BasicNotions
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}
namespace Formalism.MainStatements.RankOne
theorem _root_.solution (hKD : Pv.AmpDD.KDense) (D : D7) {Cgf : ℝ} (hC : 100 ≤ Cgf) : RankOneTor D Cgf := by
  intro L κ₀ hκ₀ hc h0 h1 _ hg
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  obtain ⟨a1, a2⟩ := gap_arith (r := D.R.rS) hk hC
  exact rankOne_core hKD L hκ₀ hc h0.ne' h1 hg a1 a2
end Formalism.MainStatements.RankOne
