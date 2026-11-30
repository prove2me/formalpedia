-- Prove2me | solution 1 for FourierJacobi.Measure.additiveHaar_real_prod_sourceJointCollisionDepth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:49:59.845808+00:00
-- url     : https://prove2.me/submissions/2f60ef54-20ed-44cf-958c-098c7e63c558

import Definitions.hex_f6.hex_ad.Def_FourierJacobi_Measure_ShellCollision
import Definitions.hex_47.hex_dc.Def_FourierJacobi_Valuations_KernelIndices
import Definitions.hex_7e.hex_33.Def_FourierJacobi_Measure_JointCollision
import Theorems.hex_0d.hex_e0.Thm_FourierJacobi_Measure_sourceJointCollisionDepth_eq_swap
import Theorems.hex_54.hex_b5.Thm_FourierJacobi_Measure_jointCollisionDepth_measurableSet
import Theorems.hex_af.hex_1c.Thm_FourierJacobi_Measure_additiveHaar_real_prod_jointCollisionDepth

set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel FourierJacobi.Valuations
open FourierJacobi FourierJacobi.Measure
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
attribute [local instance] FourierJacobi.Measure.jointCollision_t2Space
variable [MeasurableSpace K] [BorelSpace K]
attribute [local instance] FourierJacobi.Measure.jointCollision_secondCountable
attribute [local instance] FourierJacobi.Measure.jointCollision_additiveHaar_sigmaFinite
namespace FourierJacobi.Measure
theorem _root_.solution (z : K) (j h s : ℤ) (c : ℕ)
    (hz : localFieldValuation K z = (s : WithTop ℤ)) (hlocus : 2 * h = j + s) :
    ((additiveHaar K).prod (additiveHaar K)).real (sourceJointCollisionDepth K z j h c) =
      (1 - (residueCardinality K : ℝ)⁻¹) ^ 2 *
        ((residueCardinality K : ℝ) ^ (-j) * (residueCardinality K : ℝ) ^ (-h)) *
          shellCollisionProbability K c := by
  rw [Measure.real, sourceJointCollisionDepth_eq_swap K z j h s c hz,
    ← Measure.map_apply measurable_swap (jointCollisionDepth_measurableSet K z j h s c),
    Measure.prod_swap]
  change ((additiveHaar K).prod (additiveHaar K)).real (jointCollisionDepth K z j h s c) = _
  rw [additiveHaar_real_prod_jointCollisionDepth K z j h s c hz hlocus]
  ring
end FourierJacobi.Measure
