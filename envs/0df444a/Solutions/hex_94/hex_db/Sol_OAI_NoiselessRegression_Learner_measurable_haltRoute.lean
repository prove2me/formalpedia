-- Prove2me | solution 1 for OAI.NoiselessRegression.Learner.measurable_haltRoute
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:40:41.595844+00:00
-- url     : https://prove2.me/submissions/113ca621-7008-4656-bde0-7a9c625d8835

import Mathlib
import Definitions.hex_14.hex_c4.Def_ProjectionMoments
import Definitions.hex_c6.hex_d9.Def_OAI_Probability_GaussianRegression_Model
import Definitions.hex_af.hex_0d.Def_OAI_Probability_GaussianRegression_Nets__ProjectionMoments
import Definitions.hex_2d.hex_2d.Def_OAI_Probability_GaussianRegression_Gram__ProjectionMoments
import Definitions.hex_15.hex_f1.Def_OAI_Probability_GaussianRegression_ReplicaMoments__ProjectionMoments
import Definitions.hex_dd.hex_73.Def_OAI_Probability_GaussianRegression_Smoothing__ProjectionMoments
import Definitions.hex_4c.hex_f6.Def_OAI_Probability_GaussianRegression_Projection__ProjectionMoments
import Definitions.hex_94.hex_84.Def_OAI_Probability_GaussianRegression_Support__ProjectionMoments
import Definitions.hex_2f.hex_2b.Def_OAI_Probability_GaussianRegression_Blocks__ProjectionMoments
import Definitions.hex_b8.hex_1b.Def_OAI_Probability_GaussianRegression_Sphere__ProjectionMoments
import Definitions.hex_2b.hex_d9.Def_OAI_Probability_GaussianRegression_Stream__ProjectionMoments
import Definitions.hex_f6.hex_db.Def_OAI_Probability_GaussianRegression_Caps__ProjectionMoments
import Definitions.hex_bd.hex_56.Def_OAI_Probability_GaussianRegression_Execution__ProjectionMoments
import Definitions.hex_ba.hex_20.Def_OAI_Probability_GaussianRegression_Rotational__ProjectionMoments
import Definitions.hex_57.hex_1d.Def_OAI_Probability_ProjectionMoments_Graph
import Definitions.hex_6b.hex_32.Def_OAI_Probability_ProjectionMoments_Frames
import Definitions.hex_47.hex_b0.Def_OAI_Probability_ProjectionMoments_SphereDensity
import Definitions.hex_7d.hex_e1.Def_OAI_Probability_ProjectionMoments_FrameMoments
import Definitions.hex_fb.hex_c4.Def_OAI_Probability_ProjectionMoments_RieszPotential
import Definitions.hex_c8.hex_6f.Def_OAI_Probability_ProjectionMoments_Polar
import Definitions.hex_a5.hex_6f.Def_OAI_Probability_ProjectionMoments_BallMoments
import Definitions.hex_87.hex_f4.Def_OAI_Probability_ProjectionMoments_CapTests
import Definitions.hex_bc.hex_ba.Def_OAI_Probability_ProjectionMoments_CapDuality
import Definitions.hex_d2.hex_0d.Def_OAI_Probability_ProjectionMoments_WeightedCover
import Definitions.hex_10.hex_85.Def_OAI_Probability_ProjectionMoments_Stopping
import Definitions.hex_56.hex_1f.Def_OAI_Probability_ProjectionMoments_BorelRules
import Definitions.hex_8f.hex_f4.Def_OAI_Probability_ProjectionMoments_Kernels
import Definitions.hex_59.hex_64.Def_OAI_Probability_ProjectionMoments_Realization
import Definitions.hex_ad.hex_a0.Def_OAI_Probability_ProjectionMoments_StoppingKernel

open OAI OAI.NoiselessRegression OAI.NoiselessRegression.Learner
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
variable {d M : ℕ}


theorem solution {τ : ℕ → State M → (Vector d × ℝ) → Bool × State M}
    (hτ : ∀ t j, Measurable (τ t j)) (n k : ℕ) (j : State M) :
    Measurable (haltRoute τ n k j) := by
  induction k generalizing n j with
  | zero => exact measurable_const
  | succ k ih =>
    let G : (Bool × State M) × ((Fin k → Vector d) × (Fin k → ℝ)) → TaggedState M (k+1) :=
      fun p => if p.1.1 then .inr (⟨1,by omega⟩,p.1.2)
        else haltShift (haltRoute τ (n+1) k p.1.2 p.2)
    have hG : Measurable G := by
      apply measurable_from_prod_countable_right
      intro a
      by_cases ha : a.1
      · simp only [G, ha, if_true]; exact measurable_const
      · simp only [G, ha]
        exact (measurable_from_top (f := (haltShift : TaggedState M k → TaggedState M (k+1)))).comp (ih (n+1) a.2)
    have hT : Measurable (fun X : (Fin (k+1) → Vector d) × (Fin (k+1) → ℝ) => Fin.tail X.1) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply _).comp measurable_fst)
    have hT2 : Measurable (fun X : (Fin (k+1) → Vector d) × (Fin (k+1) → ℝ) => Fin.tail X.2) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply _).comp measurable_snd)
    have h0 : Measurable (fun X : (Fin (k+1) → Vector d) × (Fin (k+1) → ℝ) => (X.1 0, X.2 0)) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
    have heq : haltRoute τ n (k+1) j = G ∘ (fun X => (τ (n+1) j (X.1 0, X.2 0), (Fin.tail X.1, Fin.tail X.2))) := by
      funext X; rfl
    rw [heq]
    exact hG.comp (((hτ _ _).comp h0).prodMk (hT.prodMk hT2))

