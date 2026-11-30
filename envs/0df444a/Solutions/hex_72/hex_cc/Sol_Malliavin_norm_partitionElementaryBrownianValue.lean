-- Prove2me | solution 1 for Malliavin.norm_partitionElementaryBrownianValue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:03:15.82714+00:00
-- url     : https://prove2.me/submissions/4819b5dd-6dca-4073-a9bb-a1a9e0890303

import Definitions.hex_39.hex_1c.Def_Malliavin_ClarkOcone
import Definitions.hex_cd.hex_86.Def_Malliavin_ElementaryIto
import Theorems.hex_30.hex_86.Thm_Malliavin_inner_partitionElementaryBrownianValue

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [CompleteSpace W] [BorelSpace W]
namespace Malliavin
theorem _root_.solution
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t))
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›}
    (hnat : 𝓕 = Filtration.natural B hsm) {n : ℕ} (Q : Partition n)
    (Z : (i : Fin n) → lpMeas ℝ ℝ (𝓕 (Q.t i.castSucc)) 2 P) :
    ‖partitionElementaryBrownianValue hB hsm hnat Q Z‖ =
      ‖partitionElementaryPredictable Q Z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact inner_partitionElementaryBrownianValue hB hsm hnat Q Z Z
end Malliavin
