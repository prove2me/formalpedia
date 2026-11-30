-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:38.813812+00:00
-- url     : https://prove2.me/submissions/79ec7942-cd90-4132-8435-74c15250c6b5

import Mathlib
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_50.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseChart
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Theorems.hex_21.hex_40.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_exists_algHom_algebraicClosure_0f92ad65444a
import Theorems.hex_b6.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2
import Theorems.hex_0f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_chartPoint_mem_ca013b7a7355
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_90.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
import Theorems.hex_99.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_mem_points_iff_le_orbitIdeal_894653e45a73


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.CurveIsOrbit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace GroundTheory.Heights₂.Heights.CurveIsOrbit
theorem _root_.solution : CurveIsOrbit.Statement := by
  intro ι _ _ n W hW
  let P := toArithVariety hW
  obtain ⟨c, hc⟩ := P.exists_chart
  obtain ⟨ψ⟩ := exists_algHom_algebraicClosure (P.ChartAlg c)
  have hx := (mem_points_iff_le_orbitIdeal P _).mp (P.chartPoint_mem c hc ψ)
  refine ⟨P.chartPoint c ψ, hx.1, ?_⟩
  have : Nonempty ι := hW.1
  have : W.IsPrime := hW.2.1.1
  exact eq_of_le_of_ringKrullDim_eq hx.2 hW.2.2.2 (OrbitCurve.full ι n _ hx.1).2.2.2
end GroundTheory.Heights₂.Heights.CurveIsOrbit
