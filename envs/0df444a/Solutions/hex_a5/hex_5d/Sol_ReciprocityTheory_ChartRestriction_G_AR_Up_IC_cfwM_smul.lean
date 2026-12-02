-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IC.cfwM_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:44.614796+00:00
-- url     : https://prove2.me/submissions/5d743765-f3bf-4809-9bdf-7a2c5cb2c5bc

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.AR.Up.IC
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IC
theorem _root_.solution {r : ℕ} (X : Data E r) {ps : Frame X.Ψ r → ℝ} {a : ℝ} (h : cfwM X ps a) {t : ℝ}
    (ht : 0 < t) : cfwM X (fun x => t * ps x) (t * a) := by
  obtain ⟨⟨C, A', h1⟩, h2⟩ := h
  refine ⟨⟨t * C, t * A', fun x hx => ?_⟩, fun η hη hη' => ?_⟩
  · show t * ps x ≤ _
    exact (mul_le_mul_of_nonneg_left (h1 x hx) ht.le).trans_eq (by ring)
  · obtain ⟨C, A', h3⟩ := h2 η hη hη'
    refine ⟨t * C, t * A', fun x hx ξ hξ hτ => ?_⟩
    show t * ps x ≤ _
    exact (mul_le_mul_of_nonneg_left (h3 x hx ξ hξ hτ) ht.le).trans_eq (by ring)
end ReciprocityTheory.ChartRestriction.G.AR.Up.IC
