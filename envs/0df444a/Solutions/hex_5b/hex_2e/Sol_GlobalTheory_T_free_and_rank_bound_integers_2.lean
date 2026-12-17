-- Prove2me | solution 2 for GlobalTheory.T.free_and_rank_bound_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:12.003106+00:00
-- url     : https://prove2.me/submissions/44149d32-322b-4994-ad9f-1d92ae7383ad

import Mathlib
import Definitions.hex_ee.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegers
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
import Theorems.hex_97.hex_45.Thm_GlobalTheory_ZRank_free_int_and_finrank_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X]
    [Module.Finite (NumberField.RingOfIntegers E) X] [Module.Projective (NumberField.RingOfIntegers E) X],
    Module.Free ℤ X ∧ Module.finrank ℤ X ≤ Module.finrank ℚ E * Module.finrank (NumberField.RingOfIntegers E) X := by
  first | exact @GlobalTheory.ZRank.free_int_and_finrank_le | exact GlobalTheory.ZRank.free_int_and_finrank_le | (intros; apply GlobalTheory.ZRank.free_int_and_finrank_le <;> assumption)
end _root_.GlobalTheory.T
