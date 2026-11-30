-- Prove2me | solution 1 for GlobalTheory.LB.exists_isGen_iff_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:57.747702+00:00
-- url     : https://prove2.me/submissions/49524664-9779-4f78-bdc8-e06d2acb3a2e

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_3c.hex_93.Thm_GlobalTheory_LB_isFrame_genSec
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_LB_isFrame_ofSec_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) :
    (∃ t : LB.Gen L, t.IsGen) ↔ ∃ e : Γ(toMod L, ⊤), IsFrame e := by
  refine ⟨fun ⟨t, ht⟩ => ⟨_, isFrame_genSec hL ht ⊤⟩, fun ⟨e, he⟩ => ?_⟩
  obtain ⟨σ, rfl⟩ := (globalEquiv L).symm.surjective e
  obtain ⟨t, ht, -⟩ := (isFrame_ofSec_iff hL σ).1 he
  exact ⟨t, ht⟩
end GlobalTheory.LB
