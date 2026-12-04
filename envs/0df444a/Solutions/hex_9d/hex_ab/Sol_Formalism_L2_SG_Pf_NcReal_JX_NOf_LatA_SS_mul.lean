-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.SS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:02:17.813484+00:00
-- url     : https://prove2.me/submissions/af0409d3-e7e9-4043-a821-72259a51de81

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
open Alg
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
theorem _root_.solution {I J : FI} (hI : SS I) (hJ : SS J) : SS (I * J) := by
  intro x hx
  refine FractionalIdeal.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [star_mul']
    exact FractionalIdeal.mul_mem_mul (hI a ha) (hJ b hb)
  · intro a b ha hb
    rw [star_add]
    exact Submodule.add_mem _ ha hb
end Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
