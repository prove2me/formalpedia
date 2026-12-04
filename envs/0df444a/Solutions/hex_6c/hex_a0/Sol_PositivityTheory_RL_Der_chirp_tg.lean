-- Prove2me | solution 1 for PositivityTheory.RL.Der.chirp_tg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:15:16.679619+00:00
-- url     : https://prove2.me/submissions/5e1faaa0-abdc-4dfc-8fb2-23a0aad2d925

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_e5.hex_0a.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_NormIterComp
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix SchwartzMap LineDeriv
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Der
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
open Complex in
theorem solution (c : ℝ) {q : V → ℝ} (hq : q.HasTemperateGrowth) : (chirp c q).HasTemperateGrowth := by
  have temperate_exp : Function.HasTemperateGrowth (fun t : ℝ => cexp (I * t)) := by
    have hd : ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => cexp (I * t)) = fun t : ℝ => I ^ n * cexp (I * t) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        funext t
        rw [iteratedDeriv_succ, ih]
        have : HasDerivAt (fun t : ℝ => I ^ n * cexp (I * t)) (I ^ n * (cexp (I * t) * (I * 1))) t :=
          (((hasDerivAt_id (t : ℂ)).const_mul I).cexp.const_mul _).comp_ofReal
        rw [this.deriv]; ring
    refine ⟨Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff),
      fun n => ⟨0, 1, fun t => ?_⟩⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, norm_mul, norm_pow,
      Complex.norm_I, one_pow, one_mul, Complex.norm_exp_I_mul_ofReal]
    simp
  have h1 : (fun x => -(2 * Real.pi) * c * q x).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul hq
  exact temperate_exp.comp h1
