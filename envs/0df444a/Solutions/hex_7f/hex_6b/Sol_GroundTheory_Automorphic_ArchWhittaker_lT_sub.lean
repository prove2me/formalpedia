-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.lT_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:57.171928+00:00
-- url     : https://prove2.me/submissions/08a272a1-b337-4e2a-896e-9d1158e9eabb

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_d0.hex_57.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
variable (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ)
variable {σ l}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {x y : H} (hx : IsSm σ x) (hy : IsSm σ y) :
    lT σ l (x - y) = lT σ l x - lT σ l y := by
  rw [lT_of hx, lT_of hy, lT_of ((hGL2.smoothVectors (πσ σ)).sub_mem hx hy), ← map_sub]; rfl
end GroundTheory.Automorphic.ArchWhittaker
