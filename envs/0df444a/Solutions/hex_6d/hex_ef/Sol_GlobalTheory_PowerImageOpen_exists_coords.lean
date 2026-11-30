-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:50.857633+00:00
-- url     : https://prove2.me/submissions/0972dbb6-9c5b-4bea-86e6-aaaecc5e2812

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [FiniteDimensional ℚ_[l] LL] [IsModuleTopology ℚ_[l] LL] [IsTopologicalRing LL] :
    ∃ (d : ℕ) (e : LL ≃ₗ[ℚ_[l]] (Fin d → ℚ_[l])), Continuous e ∧ Continuous e.symm := by
  let b := Module.finBasis ℚ_[l] LL
  refine ⟨Module.finrank ℚ_[l] LL, b.equivFun, ?_, ?_⟩
  · exact IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
  · exact IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap
end GlobalTheory.PowerImageOpen
