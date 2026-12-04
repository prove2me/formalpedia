-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.SS_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:28.45774+00:00
-- url     : https://prove2.me/submissions/edb541a0-3e03-48ac-a38d-d4bc50c6ce86

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Theorems.hex_61.hex_5f.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_SS_one
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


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
theorem _root_.solution {I : FI} (hI : SS I) : SS I⁻¹ := by
  by_cases h0 : I = 0
  · subst h0
    intro x hx
    rw [_root_.inv_zero] at hx ⊢
    rw [(FractionalIdeal.mem_zero_iff _).1 hx, star_zero]
    exact (FractionalIdeal.mem_zero_iff _).2 rfl
  intro x hx
  rw [FractionalIdeal.mem_inv_iff h0] at hx ⊢
  intro y hy
  have h := SS_one _ (hx _ (hI y hy))
  rwa [star_mul, star_star, mul_comm] at h
end Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
