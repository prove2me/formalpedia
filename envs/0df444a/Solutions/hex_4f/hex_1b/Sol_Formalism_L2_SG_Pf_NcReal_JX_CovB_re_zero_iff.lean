-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.re_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:44:34.295381+00:00
-- url     : https://prove2.me/submissions/ed701104-5d35-423c-a8df-f0ba3a263370

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_66.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_embS_add_conj
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_13.hex_c0.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mixed_re
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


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
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (t : D.host.E) :
    (∀ v : InfinitePlace X.B.I.F, (embS D (X.pl v) t).re = 0) ↔ D.host.conj t = -t := by
  constructor
  · intro h
    have hy : ∀ v, reVHom X (sF t) v = 0 := by
      intro v
      show (embS D (X.pl v) (t + D.host.conj t)).re = 0
      rw [embS_add_conj, Complex.ofReal_re, h v, mul_zero]
    have hz : mixedEmbedding D.host.F (sF t) = 0 := by
      refine Prod.ext (funext fun w => ?_) (funext fun w => isEmptyElim w)
      have hw : (⟨psiP X ((psiP X).symm w.1), IsTotallyReal.isReal _⟩ :
          {w : InfinitePlace D.host.F // w.IsReal}) = w := Subtype.ext (Equiv.apply_symm_apply _ _)
      rw [← hw, mixed_re, hy]
      rfl
    have h0 : sF t = 0 := mixedEmbedding_injective D.host.F (hz.trans (map_zero _).symm)
    have h1 : t + D.host.conj t = 0 := congrArg Subtype.val h0
    linear_combination h1
  · intro hc v
    have h := congrArg Complex.re (embS_add_conj (X.pl v) t)
    rw [hc, add_neg_cancel, map_zero, Complex.zero_re, Complex.ofReal_re] at h
    linarith
end Formalism.L2.SG.Pf.NcReal.JX.CovB
