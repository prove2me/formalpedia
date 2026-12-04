-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.noReal_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:10.491908+00:00
-- url     : https://prove2.me/submissions/c2e178fa-e62c-4508-881f-6b96a9adce94

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
import Theorems.hex_b9.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_finrank_sqrt_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField
namespace Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
theorem _root_.solution (D : D7) : IsEmpty (D.host.K →+* ℝ) := by
  obtain ⟨s, hs⟩ := (finrank_sqrt_K D).2
  refine ⟨fun σ => ?_⟩
  have h := congrArg σ hs
  rw [map_pow, map_neg, map_natCast] at h
  have hd : (0 : ℝ) < D.host.d := by exact_mod_cast D.host.hyp.2.1.pos
  have := sq_nonneg (σ s)
  linarith
end Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
