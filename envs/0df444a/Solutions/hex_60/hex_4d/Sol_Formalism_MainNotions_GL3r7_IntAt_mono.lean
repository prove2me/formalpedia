-- Prove2me | solution 1 for Formalism.MainNotions.GL3r7.IntAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:58:54.893733+00:00
-- url     : https://prove2.me/submissions/9755d675-cefe-4354-a286-4333b7281572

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3r7
namespace IntAt
theorem _root_.solution {D : D7} {T : Tor D} {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {N N' : ℕ}
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    {Cmb Cmb' : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p] → Prop} (h : ∀ F, Cmb' F → Cmb F)
    (H : StandardLatticesGL3.IntAt D T lam L L' Cmb) : StandardLatticesGL3.IntAt D T lam L L' Cmb' := by
  refine ⟨fun hp F hF => H.1 hp F (h F hF), fun hp => ?_⟩
  obtain ⟨S, hS, u, hu, hu', H2⟩ := H.2 hp
  exact ⟨S, hS, u, hu, hu', fun P P' a b c d F hF => H2 P P' a b c d F (h F hF)⟩
end IntAt
end Formalism.MainNotions.GL3r7
