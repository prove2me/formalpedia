-- Prove2me | solution 1 for GlobalTheory.orbFin_KHT_cmd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:28:18.300142+00:00
-- url     : https://prove2.me/submissions/df323071-f964-4dd7-8152-d24248bf7bb7

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_54.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFrStatement
import Definitions.hex_ac.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentatives
import Theorems.hex_ed.hex_89.Thm_GlobalTheory_OrbFinCmd_exists_finset_mul_eq_of_relIndex
import Theorems.hex_1c.hex_fa.Thm_GlobalTheory_T_unitarySimilitudeIntegralSubgroup_commensurated_frobenius


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory.OrbFinCmd
namespace GlobalTheory
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ), 0 < r → ∀ s : Gr G r, ∃ S : Finset (Gr G r),
      ∀ k ∈ KHT p G.m G.n r G.Fw, ∃ s' ∈ S, ∃ k' ∈ KHT p G.m G.n r G.Fw, k * s = s' * k' := by
  intro p _ G r hr s
  exact exists_finset_mul_eq_of_relIndex _ s ((GlobalTheory.T.unitarySimilitudeIntegralSubgroup_commensurated_frobenius p G r hr).1 s).1
end GlobalTheory
