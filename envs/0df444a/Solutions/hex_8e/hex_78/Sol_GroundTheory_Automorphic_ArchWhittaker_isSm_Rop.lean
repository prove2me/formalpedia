-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.isSm_Rop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:06:40.634893+00:00
-- url     : https://prove2.me/submissions/e1b36fe5-61a3-4a27-8dc2-fae05b056762

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82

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
theorem _root_.solution {u : H} (hu : IsSm σ u) : IsSm σ (Rop σ u) :=
  (hGL2.smoothVectors (πσ σ)).add_mem (isSm_dπ σ hu lH)
    ((hGL2.smoothVectors (πσ σ)).smul_mem I (isSm_dπ σ hu lS))
end GroundTheory.Automorphic.ArchWhittaker
