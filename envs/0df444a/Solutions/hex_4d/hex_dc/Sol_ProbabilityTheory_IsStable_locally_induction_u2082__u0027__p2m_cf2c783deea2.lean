-- Prove2me | solution 1 for ProbabilityTheory.IsStable.locally_induction_u2082__u0027__p2m_cf2c783deea2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:40:51.994325+00:00
-- url     : https://prove2.me/submissions/cdc53b2b-24cb-48f1-a2ee-3bce7e71b591

import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_fc.hex_b3.Thm_ProbabilityTheory_IsStable_locally_induction_u0027__p2m_2c8fe97ae22c


  
                                                     
                                                                   
                                  
  

open MeasureTheory Filter Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [NoMaxOrder ι] [Zero E]
theorem solution {r : (ι → Ω → E) → Prop} [IsRightContinuous 𝓕]
    (hrpq : ∀ Y, r Y → p Y → Locally q 𝓕 Y P)
    (hr : IsStable 𝓕 r) (hp : IsStable 𝓕 p) (hq : IsStable 𝓕 q)
    (hrX : Locally r 𝓕 X P) (hpX : Locally p 𝓕 X P) :
    Locally q 𝓕 X P :=
  (ProbabilityTheory.IsStable.locally_induction_u0027__p2m_2c8fe97ae22c (p := fun Y ↦ r Y ∧ p Y) hq) (and_imp.2 <| hrpq ·) <|
    (hr.locally_and_iff hp).2 ⟨hrX, hpX⟩
