-- Prove2me | solution 1 for Formalism.MainNotions.GL3r7.caseAO.toA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:15.47614+00:00
-- url     : https://prove2.me/submissions/443023a4-e2e8-4060-9000-d81ef064711f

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
namespace caseAO
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {l : ℕ} [Fact l.Prime]
    {lam : Qbar →+* ℂ_[l]} {ep : ℂ_[l]} (h : caseAO D cc δ e lam ep) :
    caseA D (tor0 D cc δ) e lam ep := by
  intro d _ Po
  obtain ⟨h1, h2, be, hb, h3, -⟩ := h d Po
  exact ⟨h1, h2, be, -1, Or.inr rfl, hb,
    fun N N' L L' P P' F hA hP hP' hF => h3 N N' L L' hA P P' F hP hP' hF⟩
end caseAO
end Formalism.MainNotions.GL3r7
