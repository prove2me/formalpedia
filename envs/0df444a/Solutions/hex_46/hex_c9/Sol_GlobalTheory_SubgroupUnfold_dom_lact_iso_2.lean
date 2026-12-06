-- Prove2me | solution 2 for GlobalTheory.SubgroupUnfold.dom_lact_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:44.317593+00:00
-- url     : https://prove2.me/submissions/25f16c26-bc06-4877-ad8d-dd06abbb0674

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Theorems.hex_72.hex_a6.Thm_GlobalTheory_SubgroupUnfold_gram_lact_iso
import Theorems.hex_2c.hex_dc.Thm_GlobalTheory_FrameDom_det_map_ne
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SubgroupUnfold
theorem _root_.solution (X : Data E r) {h : GL (Fin r) E} (hh : IsIsom X.Gm h) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) : lact h x ∈ X.dom := by
  intro τ
  refine ⟨?_, fun i => ?_⟩
  · have e1 : mat (lact h x) τ = (h : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := rfl
    rw [e1, Matrix.det_mul]
    exact mul_ne_zero (GlobalTheory.FrameDom.det_map_ne τ.1 h) (hx τ).1
  · have := (hx τ).2 i
    unfold dmin at this ⊢
    rwa [gram_lact_iso X hh]
end GlobalTheory.SubgroupUnfold
