-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.exists_nonzero_physical_highestWeight_vector_tensFock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:49:59.222135+00:00
-- url     : https://prove2.me/submissions/e75bc61d-ca66-4527-84f7-bc92618b1328

import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Theorems.hex_19.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_lf_dom_block
import Theorems.hex_cb.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_parthasarathy_tensor_matrix
import Theorems.hex_3d.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_isKHWVec
import Theorems.hex_69.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_mem_physSub
import Theorems.hex_da.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_mem_tensFock
import Theorems.hex_0f.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_ne_zero
import Theorems.hex_04.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_conjTranspose
import Theorems.hex_ad.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_kRel
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_mulVec_single
import Theorems.hex_14.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_killed_by_lowering
import Theorems.hex_9a.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (ε : Fin n → Bool) {E : Fin n → Fin n → Module.End ℂ N} (hE : IsGlRep E)
    {lam : Fin n → ℝ} (hlam : BlockAnti ε lam) {V : Submodule ℂ N} (hV : IsKIrrHW ε E (lowK ε lam) V) :
    ∃ x ∈ tensFock (n := n) V, x ∈ physicalSubspace ε ∧ x ≠ 0 ∧
      IsKHWVec ε (diagE ε (eT E) cpT cmT) (lam - rhoC ε + rhoHol ε) x := by
  classical
  have hF : Formalism.REAL.KRel ε E := fun a b c d _ _ => hE a b c d
  obtain ⟨x, hxV, hx0, hxw, hxh⟩ := HW.parthasarathy_tensor_matrix ε hF hV (lfMat_kRel ε)
    (fun a b h => lfMat_conjTranspose ε h) (ν := rhoHol ε - rhoN ε) (f := Pi.single (lowerWedgeAlt ε) 1)
    (fun h => by simpa using congrFun h (lowerWedgeAlt ε))
    (fun a => lfMat_mulVec_single ε a a (lowerWedgeAlt ε) _ (lowerWedge_weight ε a))
    (fun a b hba he => by
      simpa using lfMat_mulVec_single ε a b (lowerWedgeAlt ε) 0 (by rw [lowerWedge_killed_by_lowering ε hba he, zero_smul]))
    (lf_dom_block hlam)
  refine ⟨lfLift ε x, lfLift_mem_tensFock ε hxV, lfLift_mem_physSub ε x, lfLift_ne_zero ε hx0, ?_⟩
  have hμ : lam - rhoC ε + rhoHol ε = lowK ε lam + (rhoHol ε - rhoN ε) := by
    unfold lowK; abel
  rw [hμ]
  exact lfLift_isKHWVec ε hxw hxh
end ReciprocityTheory.ChartRestriction.DS.TRGap
