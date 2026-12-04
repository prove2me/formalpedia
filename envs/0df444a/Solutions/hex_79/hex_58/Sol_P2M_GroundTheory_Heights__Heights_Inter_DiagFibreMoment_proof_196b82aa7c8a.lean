-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_proof_196b82aa7c8a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:41.886248+00:00
-- url     : https://prove2.me/submissions/3013347b-fde2-4c42-ae5d-f3fdc7469d94

import Mathlib
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Definitions.hex_9d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreMoment
import Definitions.hex_cf.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreFubini
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Theorems.hex_ff.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_sum_diagWordMomentPoly_9aef1d764d08
import Theorems.hex_4e.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_fibreMomentPoly_eq_f9464c0e6e97
import Theorems.hex_6a.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_fibreMomentPoly_eq_7206128ce555
import Theorems.hex_9a.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_pushMomentPoly_eq_25595f624ad8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagFibreMoment
namespace GroundTheory.Heights₂.Heights.Inter.DiagFibreMoment
theorem _root_.solution (h : DiagFibreFubini.Statement) : DiagFibreMoment.Statement := by
  intro D S X A X₀ X₁ A₀ hX hA hAb p0 p1 pA k hk hkD
  obtain ⟨Λ, hw, hp⟩ := h D S X A X₀ X₁ A₀ hX hA hAb p0 p1 pA k hk hkD
  rw [Finset.sum_congr rfl fun i hi => hw i (Finset.mem_range.1 hi), ← Finset.mul_sum, ← map_sum,
    sum_diagWordMomentPoly, fibreMomentPoly_eq, hp, FibreLocal.pushMomentPoly_eq k hk, C_mul', map_smul,
    map_neg, smul_eq_mul]
  ring
end GroundTheory.Heights₂.Heights.Inter.DiagFibreMoment
