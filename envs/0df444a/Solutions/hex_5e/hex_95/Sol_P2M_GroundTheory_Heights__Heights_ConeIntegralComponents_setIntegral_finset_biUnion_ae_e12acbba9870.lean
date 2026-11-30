-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_setIntegral_finset_biUnion_ae_e12acbba9870
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:39.305904+00:00
-- url     : https://prove2.me/submissions/d0d30ec2-a414-4b95-915a-d9bf593d2783

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ConeIntegralComponents
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ConeIntegralComponents
theorem _root_.solution {ι X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (t : Finset ι) {s : ι → Set X} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → μ (s i ∩ s j) = 0) (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hs' : ∀ i ∈ t, MeasurableSet (s i) := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have hf' : ∀ i ∈ t, IntegrableOn f (s i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdis : AEDisjoint μ (s a) (⋃ i ∈ t, s i) := by
      change μ (s a ∩ ⋃ i ∈ t, s i) = 0
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff t.countable_toSet).2 fun i hi => ?_
      exact hd a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun hai => ha (hai ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union₀ hdis (Finset.measurableSet_biUnion t hs').nullMeasurableSet
        (hf a (Finset.mem_insert_self a t)) (integrableOn_finset_iUnion.2 hf'),
      ih hs' (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) hf']
end GroundTheory.Heights₂.Heights.ConeIntegralComponents
