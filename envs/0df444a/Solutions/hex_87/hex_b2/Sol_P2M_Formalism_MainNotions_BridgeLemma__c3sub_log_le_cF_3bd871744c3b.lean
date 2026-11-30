-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_log_le_cF_3bd871744c3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:32.504619+00:00
-- url     : https://prove2.me/submissions/fc9e2d9b-62f2-46cf-9f15-eecd382f743b

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound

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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (f : ℕ) (hf : 1 ≤ f) : Real.log f ≤ cF f := by
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hf0 : (f:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h20 : (2:ℝ) ≠ 0 := by norm_num
  have hlogf : 0 ≤ Real.log f := Real.log_nonneg hf'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hq : Real.log f ≤ Real.log f / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    nlinarith
  have hlg : lg2f f = 1 + Real.log f / Real.log 2 := by
    unfold lg2f Real.logb
    rw [Real.log_mul h20 hf0, add_div, div_self hl2.ne']
  unfold cF
  rw [hlg]
  linarith
end Formalism.MainNotions.BridgeLemma₂
