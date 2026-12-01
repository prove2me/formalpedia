-- Prove2me | solution 1 for WiesemannRMDP.SRect.prop_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:22:40.47116+00:00
-- url     : https://prove2.me/submissions/a159d567-1668-44e3-970a-fe055f18dfa7

import Definitions.hex_4e.hex_9b.Def_FoundationsML_ReinforcementLearning_InducedReward
import Definitions.hex_81.hex_15.Def_FoundationsML_ReinforcementLearning_InducedTransition
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_fd.hex_8b.Def_WiesemannRMDP_SRect_Model
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace WiesemannRMDP.SRect

open FoundationsML.ReinforcementLearning Matrix

/-- Proposition 3.1 (b) (Wiesemann, Kuhn & Rustem, *Robust Markov Decision Processes*,
Optimization Online 2610, revision of February 9, 2012, p. 15): for given `π ∈ Π` and `ξ ∈ Ξ`,
`w ∈ ℝ^S` satisfies `w = r̂(π; ξ) + λ P̂(π; ξ) w` if and only if `w = v(π; ξ)`.

**Formalization Note.** `v` is the series (8) (`Model.v`), not the solution of the equation, so
the statement has content. The standing assumptions of §1–§2.1 are `Model.Standing`;
`Π` is the set of stationary randomized policies (`IsPolicy`). -/
theorem _root_.solution {St Act : Type*} [Fintype St] [DecidableEq St] [Fintype Act]
    [Nonempty St] [Nonempty Act] {q L : ℕ} (M : Model St Act q L) (hM : M.Standing)
    (π : St → Act → ℝ) (hπ : IsPolicy π) (ξ : Fin q → ℝ) (hξ : ξ ∈ M.Xi) (w : St → ℝ) :
    w = M.rhat π ξ + M.lam • (M.Phat π ξ *ᵥ w) ↔ w = M.v π ξ := by
  classical
  let P := M.Phat π ξ
  let R := M.rhat π ξ
  let A : Matrix St St ℝ := M.lam • P
  let L : (St → ℝ) →L[ℝ] (St → ℝ) := A.mulVecLin.toContinuousLinearMap
  have hprob := hM.2.2.2.1 ξ hξ
  have hdiscount := hM.2.2.2.2.2.1
  have hp (s t : St) : 0 ≤ P s t := Finset.sum_nonneg fun a _ =>
    mul_nonneg ((hπ s).1 a) ((hprob s a).1 t)
  have hs (s : St) : ∑ t, P s t = 1 := by
    change ∑ t, ∑ a, π s a * M.pXi ξ s a t = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,(fun a => (hprob s a).2),mul_one]
    exact (hπ s).2
  have hP (x : St → ℝ) : ‖P *ᵥ x‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro s
    change ‖∑ t, P s t * x t‖ ≤ ‖x‖
    calc
      _ ≤ ∑ t, ‖P s t * x t‖ := norm_sum_le _ _
      _ ≤ ∑ t, P s t * ‖x‖ := Finset.sum_le_sum (fun t _ => by
        rw [norm_mul,Real.norm_of_nonneg (hp s t)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x t) (hp s t))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  have hA (x : St → ℝ) : ‖A *ᵥ x‖ ≤ M.lam * ‖x‖ := by
    dsimp [A]
    rw [Matrix.smul_mulVec,norm_smul,Real.norm_of_nonneg hdiscount.1.le]
    exact mul_le_mul_of_nonneg_left (hP x) hdiscount.1.le
  let f (n : ℕ) := (A ^ n) *ᵥ R
  have hf0 : f 0 = R := by simp [f]
  have hf (n : ℕ) : f (n+1) = A *ᵥ f n := by
    dsimp [f]
    rw [pow_succ',Matrix.mulVec_mulVec]
  have hbound (n : ℕ) : ‖f n‖ ≤ M.lam ^ n * ‖R‖ := by
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
      rw [hf,pow_succ',mul_assoc]
      exact (hA (f n)).trans (mul_le_mul_of_nonneg_left ih hdiscount.1.le)
  have hgeom : Summable (fun n : ℕ => M.lam ^ n) :=
    summable_geometric_of_norm_lt_one (by simpa only [Real.norm_of_nonneg hdiscount.1.le] using hdiscount.2)
  have hsum : Summable f := hgeom.mul_right (‖R‖) |>.of_norm_bounded hbound
  have hv : M.v π ξ = R + A *ᵥ M.v π ξ := by
    change (∑' n, f n) = R + L (∑' n, f n)
    rw [L.map_tsum hsum]
    simpa only [hf0,hf,show ∀ x, L x = A *ᵥ x from fun _ => rfl] using hsum.tsum_eq_zero_add
  constructor
  · intro hw
    have hh : w - M.v π ξ = A *ᵥ (w - M.v π ξ) := by
      rw [Matrix.mulVec_sub]
      have h := congrArg₂ (· - ·)
        (show w = R + A *ᵥ w by simpa [R,A,P,Matrix.smul_mulVec] using hw) hv
      simpa only [add_sub_add_left_eq_sub] using h
    have hle := hA (w - M.v π ξ)
    rw [← hh] at hle
    have hz : ‖w - M.v π ξ‖ = 0 := by
      have hh := mul_nonneg (sub_nonneg.mpr hdiscount.2.le) (norm_nonneg (w - M.v π ξ))
      by_contra hn
      have hp := mul_pos (sub_pos.mpr hdiscount.2) (lt_of_le_of_ne (norm_nonneg (w - M.v π ξ)) (Ne.symm hn))
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro rfl
    simpa [R,A,P,Matrix.smul_mulVec] using hv


end WiesemannRMDP.SRect
