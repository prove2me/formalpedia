-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.H1.IntegralRingEmbedding.mem_intRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:22.520517+00:00
-- url     : https://prove2.me/submissions/fba28245-4dbc-41ce-9674-34369705a20e

import Definitions.hex_76.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_NakayamaChar
import Definitions.hex_2c.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IntegralRingEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.IntegralRingEmbedding
open Module
variable {F : Type} [Field F] (v : AddValuation F (WithTop ℚ))
theorem solution {a : F} : a ∈ intRing v ↔ 0 ≤ v a := by 
  exact Iff.rfl
