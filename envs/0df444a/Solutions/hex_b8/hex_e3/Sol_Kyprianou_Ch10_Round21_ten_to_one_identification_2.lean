-- Prove2me | solution 2 for Kyprianou.Ch10.Round21.ten_to_one_identification
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T04:49:52.445484+00:00
-- url     : https://prove2.me/submissions/85fa4825-b7d1-4815-b58c-1552dadd1d84

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Ten to one: the identification theorem.  From the branching and the
conditional Markov property, the cumulant solves the ODE and the Laplace
transform is the exponential of the cumulant.  This is the well-posed
identification leaf `child_certtheorem10_1_conservative`, stated with its
existence quantifiers intact.

The proof is the Proved donor `Kyprianou.Ch10.Draft.result_10_1`, whose
statement is the certificate `certTheorem10_1` of the leaf: the source type
`theorem10_1_source_type` itself.  The card adds no hypothesis and no
clause. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ∃ (u : ℝ → Time → ℝ) (T : Mechanism.Parameters),
        Mechanism.HasCumulantODE u T ∧
        ∀ (x t theta : Time),
          laplace Y x t theta =
            expNegMass (Real.toNNReal (u (t : ℝ) theta)) (x : Mass) := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y hB hM hC
  exact (Kyprianou.Ch10.Draft.result_10_1 : Kyprianou.Ch10.StageD1Certificates.certTheorem10_1) Ω m Y hB hM hC
