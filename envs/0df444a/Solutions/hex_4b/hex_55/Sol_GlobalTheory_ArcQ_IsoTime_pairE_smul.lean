-- Prove2me | solution 1 for GlobalTheory.ArcQ.IsoTime.pairE_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:44.650061+00:00
-- url     : https://prove2.me/submissions/9f2882c0-12f0-4f52-97de-21a7507df11c

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfSumSq
import Theorems.hex_f7.hex_59.Thm_GlobalTheory_ArcQ_IsoTime_trace_mul_pairE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.IsoTime
variable {E : Type} [Field E] [NumberField E] {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
namespace GlobalTheory.ArcQ.IsoTime
theorem _root_.solution (ξ : Module.Dual ℤ X) (a : 𝓞 E) (x : X) : pairE ξ (a • x) = (a : E) * pairE ξ x := by
  have h : ∀ j, Algebra.traceForm ℚ E (pairE ξ (a • x) - (a : E) * pairE ξ x) (integralBasis E j) = 0 := by
    intro j
    rw [Algebra.traceForm_apply, integralBasis_apply, mul_comm, mul_sub, map_sub, ← mul_assoc]
    have h1 := trace_mul_pairE ξ (RingOfIntegers.basis E j) (a • x)
    have h2 := trace_mul_pairE ξ (RingOfIntegers.basis E j * a) x
    rw [mul_smul, ← h1] at h2
    push_cast at h2
    erw [h2]
    exact sub_self _
  have h0 : Algebra.traceForm ℚ E (pairE ξ (a • x) - (a : E) * pairE ξ x) = 0 :=
    (integralBasis E).ext h
  refine sub_eq_zero.mp ((traceForm_nondegenerate ℚ E).1 _ fun n => ?_)
  rw [h0]; rfl
end GlobalTheory.ArcQ.IsoTime
