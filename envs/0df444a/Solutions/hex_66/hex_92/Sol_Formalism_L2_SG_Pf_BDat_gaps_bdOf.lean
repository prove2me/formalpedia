-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.gaps_bdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:39:14.951078+00:00
-- url     : https://prove2.me/submissions/82a8b55a-3cf1-44e5-b1f6-4427f7b5efce

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Theorems.hex_2a.hex_93.Thm_Formalism_L2_SG_Pf_BDat_m_le_k
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bd.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_m_le_k
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution {Ch Cg Cg' b : ℝ} {u u' : D.what₂.Word} {θ : ℝ} {hT : 0 < Tr D u} {hT' : 0 < Tr D u'}
    (I : Inputs D u u' θ hT hT') (hok : ∀ τ, LocOk D Ch Cg (I.L τ) (lamSH D.R (D.hc τ)) (kaRe D) b (kaRe D))
    (hg : ∀ τ, AllGaps (lamD D τ) (Cg' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)) (h0 : 0 ≤ Cg) (h1 : Cg ≤ Cg') :
    ∀ τ, AllGaps ((bdOf I hok).L τ).lam (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4) := by
  intro τ s s' hss
  have hm := m_le_k D
  have hm0 : (0 : ℝ) ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4 ≤ Cg' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := by
    have h3 : 0 ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := pow_nonneg hm0 3
    have : Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ≤ Cg' * D.R.k :=
      mul_le_mul h1 hm hm0 (h0.trans h1)
    calc Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4 = (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ)) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := by
          ring
      _ ≤ (Cg' * D.R.k) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := mul_le_mul_of_nonneg_right this h3
  exact key.trans (hg τ s s' hss)
end Formalism.L2.SG.Pf.BDat
