-- Prove2me | solution 1 for Formalism.MainNotions.GL3r7.ThetaTheoremsAB.toE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:15.450135+00:00
-- url     : https://prove2.me/submissions/5513a711-eece-4937-958b-53e821a70f61

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_04.hex_17.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Theorems.hex_69.hex_23.Thm_Formalism_MainNotions_GL3r7_TheoremBEvenRanks_toB
import Theorems.hex_4a.hex_30.Thm_Formalism_MainNotions_GL3r7_caseAO_toA
import Theorems.hex_64.hex_71.Thm_Formalism_MainNotions_GL3r7_caseBO_case_B_of_case_B_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3r7
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.FormalGroupJets Formalism.MainNotions.StandardLatticesGL3 Classical
namespace Formalism.MainNotions.GL3r7
namespace ThetaTheoremsAB
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} (h : ThetaTheoremsAB D cc δ e) :
    ConclusionE₂ D (tor0 D cc δ) e := by
  intro l _ lam h5 hc
  obtain ⟨ep, h1, h2, hA, hB⟩ := h l lam h5 hc
  exact ⟨ep, h1, h2, hA.toA, hB.case_B_of_case_B_pair.toB⟩
end ThetaTheoremsAB
end Formalism.MainNotions.GL3r7
