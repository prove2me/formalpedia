-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.castV_inj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:13:22.877833+00:00
-- url     : https://prove2.me/submissions/114fef74-55be-4cf3-b905-3b9c7e7ea863

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem solution {n' m r K : ℕ} (hk : m + 1 = r + K) : Function.Injective (castV (n' := n') hk) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hv
  simp only [castV, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at hv
  obtain ⟨h1, h2⟩ := hv
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

