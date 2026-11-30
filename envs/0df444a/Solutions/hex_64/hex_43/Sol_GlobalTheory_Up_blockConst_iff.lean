-- Prove2me | solution 1 for GlobalTheory.Up.blockConst_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:14:59.432963+00:00
-- url     : https://prove2.me/submissions/410fc42a-eb44-4b9a-8cd5-182390bbae9a

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_41.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_8a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneLeMinorOfIsOrth
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Theorems.hex_88.hex_68.Thm_GlobalTheory_Up_blockConst_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory GlobalTheory.Up
variable {r : ℕ} {X : Data E r} {la la' : Wt X.Ψ r}
namespace GlobalTheory.Up
theorem _root_.solution : BlockConst X la ↔
    ∃ a a' : X.Ψ → ℤ, la = fun τ (i : Fin r) => if (i : ℕ) < X.p0 then a τ else a' τ := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · refine ⟨fun τ => if hi : ∃ i : Fin r, (i : ℕ) < X.p0 then la τ hi.choose else 0,
      fun τ => if hi : ∃ i : Fin r, ¬ (i : ℕ) < X.p0 then la τ hi.choose else 0, ?_⟩
    funext τ i
    beta_reduce
    by_cases hi : (i : ℕ) < X.p0
    · have hex : ∃ i : Fin r, (i : ℕ) < X.p0 := ⟨i, hi⟩
      rw [if_pos hi, dif_pos hex]
      exact h τ _ _ (iff_of_true hi hex.choose_spec)
    · have hex : ∃ i : Fin r, ¬ (i : ℕ) < X.p0 := ⟨i, hi⟩
      rw [if_neg hi, dif_pos hex]
      exact h τ _ _ (iff_of_false hi hex.choose_spec)
  · rintro ⟨a, a', rfl⟩
    exact blockConst_ite a a'
end GlobalTheory.Up
