-- Prove2me | solution 1 for GlobalTheory.AtPBd.sig_iter_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:17:01.591812+00:00
-- url     : https://prove2.me/submissions/cc127dfe-6502-4a2b-b801-cd11148ca2a1

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
import Theorems.hex_66.hex_21.Thm_GlobalTheory_AtPBd_sig_iter_apply
import Theorems.hex_29.hex_a0.Thm_GlobalTheory_LKLoc_sig_iterate_r
import Theorems.hex_6e.hex_1b.Thm_GlobalTheory_LKRes_sigRes_iterate_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (r : ℕ)
namespace GlobalTheory.AtPBd
theorem _root_.solution {r : ℕ} (hr : 0 < r) (g : Gr G r) : (⇑(sigG G r))^[r] g = g := by
  rw [sig_iter_apply]
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact GlobalTheory.LKLoc.sig_iterate_r p (GlobalTheory.LKRes.Q0 p) inferInstance 1 r hr g.1
  · exact sigRes_iterate_eq_self p (G.Fw i) G.n r hr (g.2 i)
end GlobalTheory.AtPBd
