-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ffa_rreg_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:04:34.146923+00:00
-- url     : https://prove2.me/submissions/7309a817-280b-45cf-a61c-69269a9e60ae

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Theorems.hex_16.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_rreg_inv
import Theorems.hex_2f.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_rreg_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (k : S7.KG ε) (x y : L2 ε) :
    inner ℂ (rreg ε (S7.toMK k) x) y = inner ℂ x (rreg ε (S7.toMK k⁻¹) y) := by
  calc inner ℂ (rreg ε (S7.toMK k) x) y
      = inner ℂ (rreg ε (S7.toMK k) x) (rreg ε (S7.toMK k) (rreg ε (S7.toMK k⁻¹) y)) := by
        rw [ffa_rreg_inv]
    _ = inner ℂ x (rreg ε (S7.toMK k⁻¹) y) := ffa_rreg_inner k x _
end ReciprocityTheory.ChartRestriction.DS
