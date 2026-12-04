-- Prove2me | solution 1 for GlobalTheory.Adelic.projTuple.comb_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:09:24.665986+00:00
-- url     : https://prove2.me/submissions/006273e2-43db-4ef1-b0a6-ecdc4d2a6e96

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
open GlobalTheory.Adelic.projTuple
namespace GlobalTheory.Adelic.projTuple
theorem _root_.solution : lineBC.comb ![1, 0] = secPull (coord ℚ 1 0) ((projSys ℚ 1).bcFst ℚ) := by
  refine (Fin.sum_univ_two _).trans ?_
  change algebraMap ℚ Γ(lineBC.Y, ⊤) 1 • _ + algebraMap ℚ Γ(lineBC.Y, ⊤) 0 • _ = _
  rw [map_one, map_zero, one_smul, zero_smul, add_zero]
  rfl
end GlobalTheory.Adelic.projTuple
