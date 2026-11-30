-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittaker_map_d__4d131d468457
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:27:09.941931+00:00
-- url     : https://prove2.me/submissions/501ee071-682e-4be0-9a3b-dddb6b0cc804

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_0d.hex_be.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivOp_map
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {u : H} (hu : IsSm σ u) (g : FiltrationCocycleLiftCriterion) (X : gl2) :
    σ g (dπ σ X u) = dπ σ (hGL2.Ad g X) (σ g u) :=
  (hGL2.derivOp_map (πσ σ) hu g X).symm
end GroundTheory.Automorphic.ArchWhittaker
