-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFibreMultiHomogeneous_proof_7a2ef7a4ee08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:35:53.702479+00:00
-- url     : https://prove2.me/submissions/83b21ca9-1161-4a35-a518-7409dee3b1d2

import Mathlib
import Definitions.hex_c7.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreLast
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_ba.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LiftZComponent
import Theorems.hex_60.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_component_map_472fbc4efe30
import Theorems.hex_90.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_component_mem_d0b72ecac493
import Theorems.hex_3c.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_exists_clear_79d57326ea96
import Theorems.hex_bd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_aeval_liftZ_4942534c525a
import Theorems.hex_bd.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_liftZ_component_512f388a805f
import Theorems.hex_7f.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_isMultiHomogIdeal_of_isHomogeneous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
attribute [local instance] MvPolynomial.weightedGradedAlgebra
open FibreMultiHomogeneous
namespace GroundTheory.Heights₂.Heights.Inter
namespace ArithmeticIntersectionFibreMultiHomogeneous
theorem _root_.solution : ArithmeticIntersectionFibreMultiHomogeneous.Statement := by
  intro K _ ι _ K' _ ι' _ κ v p _ W' hv hp hW G'
  classical
  refine cyc_isMultiHomogIdeal_of_isHomogeneous fun k n f hf => ?_
  rw [show (DirectSum.decompose (weightedHomogeneousSubmodule G'.Φ (cycBlockWt k)) f n : MvPolynomial _ G'.Φ) =
    weightedHomogeneousComponent (cycBlockWt k) n f from MvPolynomial.decompose'_apply _ _ f n]
  obtain ⟨b, hb, F, e⟩ := exists_clear G' f
  rw [fibreIdeal, RingHom.mem_ker] at hf ⊢
  have hF : liftZ κ v F ∈ W' := by
    rw [← G'.genericFibre_ker_target, RingHom.mem_ker, aeval_liftZ, ← e, map_mul, aeval_C]
    simp [hf]
  have hc := component_mem hp hW k.1 n hF
  rw [liftZ_component hv, ← G'.genericFibre_ker_target, RingHom.mem_ker, aeval_liftZ, ← component_map, ← e,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at hc
  exact (mul_eq_zero.1 hc).resolve_left ((map_ne_zero _).2 hb)
end ArithmeticIntersectionFibreMultiHomogeneous
end GroundTheory.Heights₂.Heights.Inter
