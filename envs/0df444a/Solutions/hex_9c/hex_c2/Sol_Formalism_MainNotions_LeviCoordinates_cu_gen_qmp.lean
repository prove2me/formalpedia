-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_gen_qmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:16:14.692873+00:00
-- url     : https://prove2.me/submissions/6ef6c267-2a14-41ed-9be7-add53421f14a

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (h : Measurable fun p : G × G => p.1 * p.2) (ν : Measure G) [SFinite ν] (x : G) :
    Measure.QuasiMeasurePreserving (fun p : G × G => p.1 * x * p.2) (ν.prod μ) μ := by
  have hm : Measurable (fun p : G × G => p.1 * x * p.2) :=
    h.comp ((h.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs, Measure.measure_prod_null (hm hs)]
  refine Filter.Eventually.of_forall fun m => ?_
  show μ ((fun g => m * x * g) ⁻¹' s) = 0
  rw [measure_preimage_mul, h0]
end Formalism.MainNotions.LeviCoordinates
