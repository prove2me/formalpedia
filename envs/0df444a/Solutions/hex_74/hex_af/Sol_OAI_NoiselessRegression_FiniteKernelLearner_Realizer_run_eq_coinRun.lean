-- Prove2me | solution 1 for OAI.NoiselessRegression.FiniteKernelLearner.Realizer.run_eq_coinRun
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:42:59.904012+00:00
-- url     : https://prove2.me/submissions/9ea6f88c-d023-4c90-a24a-53a1ca6fbd1d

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

open OAI OAI.NoiselessRegression OAI.NoiselessRegression.FiniteKernelLearner
open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped ENNReal NNReal RealInnerProductSpace
open Learner
variable {d M T : ℕ}


theorem solution {K : FiniteKernelLearner d M T} (R : K.Realizer)
    (s : UnitSphere d) (ω : Tape M T) (x : Samples d T) {n : ℕ} (hn : n ≤ T) :
    R.toLearner.run s ω x n = decodeTagged
      (coinRun R.taggedTransition n (taggedStart ω.1)
        (fun i => (x (Fin.castLE hn i),⟪s.val,x (Fin.castLE hn i)⟫))
        (fun i => ω.2.1 (Fin.castLE hn i))) := by
  induction n with
  | zero =>
    show R.toLearner.start ω = decodeTagged (taggedStart ω.1)
    by_cases h : ω.1.1 <;> simp [Learner.start, taggedStart, Realizer.toLearner, h, decodeTagged]
  | succ n ih =>
    have ih' := ih (by omega)
    have hc : coinRun R.taggedTransition (n+1) (taggedStart ω.1)
        (fun i => (x (Fin.castLE hn i),⟪s.val,x (Fin.castLE hn i)⟫))
        (fun i => ω.2.1 (Fin.castLE hn i)) =
        R.taggedTransition (n+1) (coinRun R.taggedTransition n (taggedStart ω.1)
          (fun i => (x (Fin.castLE (by omega) i),⟪s.val,x (Fin.castLE (by omega) i)⟫))
          (fun i => ω.2.1 (Fin.castLE (by omega) i)))
          (x ⟨n,by omega⟩,⟪s.val,x ⟨n,by omega⟩⟫) (ω.2.1 ⟨n,by omega⟩) := rfl
    rw [hc]
    simp only [Learner.run]
    rw [ih']
    generalize coinRun R.taggedTransition n (taggedStart ω.1)
          (fun i => (x (Fin.castLE (by omega) i),⟪s.val,x (Fin.castLE (by omega) i)⟫))
          (fun i => ω.2.1 (Fin.castLE (by omega) i)) = c
    cases c with
    | inl j =>
      simp only [decodeTagged, Realizer.taggedTransition, dif_pos (show n < T by omega),
        dif_pos (show n+1 ≤ T by omega), destination, Realizer.toLearner,
        dif_pos (show 0 < n+1 ∧ n+1 ≤ T by omega), real_inner_comm (x ⟨n,_⟩) s.val, Nat.add_sub_cancel]
      split_ifs <;> rfl
    | inr p =>
      obtain ⟨t,j⟩ := p
      rfl

