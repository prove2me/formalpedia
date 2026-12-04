-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.omg_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:48:01.602058+00:00
-- url     : https://prove2.me/submissions/7c709ea3-648a-4b92-b34a-b51284998cd1

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9e.hex_95.Thm_Formalism_HC_HostRaw_d_mod_eight
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution : IsIntegral ℤ (omg D) := by
  have hd : D.host.d % 8 = 7 := by
    first
      | exact D.host.d_mod_eight
      | exact Formalism.HC.HostRaw.d_mod_eight _
      | exact Formalism.HC.HostRaw.d_mod_eight
  have h2 : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := D.host.sqd_sq
  have hk : (D.host.d + 1) / 4 * 4 = D.host.d + 1 := Nat.div_mul_cancel (by omega)
  have hk' : ((((D.host.d + 1) / 4 : ℕ) : ℤ) : D.host.E) * 4 = (D.host.d : D.host.E) + 1 := by
    exact_mod_cast hk
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (((D.host.d + 1) / 4 : ℕ) : ℤ), ?_, ?_⟩
  · first
      | monicity!
      | monicity
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    show ((1 + D.host.sqrtMinusD) / 2) ^ 2 - (1 + D.host.sqrtMinusD) / 2 +
      (algebraMap ℤ D.host.E) (((D.host.d + 1) / 4 : ℕ) : ℤ) = 0
    rw [algebraMap_int_eq, eq_intCast]
    linear_combination (1 / 4 : D.host.E) * h2 + (1 / 4 : D.host.E) * hk'
end Formalism.L2.SG.Pf.NcReal.JX.CovB
