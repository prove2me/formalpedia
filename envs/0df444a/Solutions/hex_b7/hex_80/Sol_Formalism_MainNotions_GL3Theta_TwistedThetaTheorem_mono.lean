-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.TwistedThetaTheorem.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:19:34.43306+00:00
-- url     : https://prove2.me/submissions/44a15a30-6660-48d6-b637-0ad725079aa6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Theta
namespace TwistedThetaTheorem
theorem _root_.solution {D : D7} {C : ℝ} {X X' : Ideal (𝓞 D.host.K) → ℂ → FamE D → Prop}
    (hX : ∀ cc δ e, X cc δ e → X' cc δ e) (h : TwistedThetaTheorem D C X) : TwistedThetaTheorem D C X' := by
  intro cc hcc δ hδ
  obtain ⟨h1, h2, h3⟩ := h cc hcc δ hδ
  refine ⟨h1, h2, fun χ hχ => ?_⟩
  obtain ⟨e, he, hf, hx⟩ := h3 χ hχ
  exact ⟨e, he, hf, hX _ _ _ hx⟩
end TwistedThetaTheorem
end Formalism.MainNotions.GL3Theta
