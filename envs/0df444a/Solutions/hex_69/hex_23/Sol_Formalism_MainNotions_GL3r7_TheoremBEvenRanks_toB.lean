-- Prove2me | solution 1 for Formalism.MainNotions.GL3r7.TheoremBEvenRanks.toB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:12.49594+00:00
-- url     : https://prove2.me/submissions/b219dde7-324e-42e9-b739-0b4adccf78e5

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
namespace TheoremBEvenRanks
theorem _root_.solution {D : D7} {T : Tor D} {e : FamE D} {l : ℕ} [Fact l.Prime] {lam : Qbar →+* ℂ_[l]}
    {ep : ℂ_[l]} (h : TheoremBEvenRanks D T e lam ep) : caseB D T e lam ep := by
  intro hf
  obtain ⟨h1, h2, be, hb, h3⟩ := h hf
  exact ⟨h1, h2, be, 1, -1, norm_one, Or.inr rfl, hb,
    fun N N' L L' P P' F hA hP hP' hF => h3 N N' L L' hA P P' F hP hP' hF⟩
end TheoremBEvenRanks
end Formalism.MainNotions.GL3r7
