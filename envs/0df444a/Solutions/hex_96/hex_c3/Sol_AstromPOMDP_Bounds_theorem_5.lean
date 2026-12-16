-- Prove2me | solution 1 for AstromPOMDP.Bounds.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:41:48.097945+00:00
-- url     : https://prove2.me/submissions/f2b59efe-7e6a-47ae-bdaf-338159b024ca

import Definitions.hex_5f.hex_91.Def_AstromPOMDP_Bounds_Model
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Ring
open AstromPOMDP.Bounds
set_option autoImplicit false

universe v
variable {St : Type*} {Obs : Type v} [Fintype St] [Fintype Obs] {d N : ℕ}

private theorem completeLe (m : Model St Obs d N) (n : ℕ) (i : St) (u : m.U) :
    completeStages m (n+1) i ≤ completeRHS m (N-n) (completeStages m n) i u.val := by
  have hc : ContinuousOn (completeRHS m (N-n) (completeStages m n) i) m.U := by
    unfold completeRHS
    apply (m.g_cont _ _).add
    apply continuousOn_finsetSum
    intro j _
    exact (m.P_cont _ _ _).mul continuousOn_const
  rw [completeStages]
  apply ciInf_le
  obtain ⟨c,hc⟩ := m.U_compact.bddBelow_image hc
  refine ⟨c, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact hc ⟨v.val, v.property, rfl⟩

private theorem observationSum (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (i : St) : ∑ j, z m t u w j i = predict m t u w i := by
  unfold z predict
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, m.q_sum, one_mul, mul_comm]

private theorem postScale (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (j : Obs) (i : St) :
    l1 (z m t u w j) * posterior m t u w j i = z m t u w j i := by
  unfold posterior
  by_cases h : l1 (z m t u w j) = 0
  · have hi : |z m t u w j i| ≤ l1 (z m t u w j) :=
      Finset.single_le_sum (f := fun k => |z m t u w j k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [h] at hi
    rw [h, zero_mul, abs_nonpos_iff.mp hi]
  · exact mul_div_cancel₀ _ h

private theorem average (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (L : St → ℝ) :
    ∑ j, l1 (z m t u w j) * (∑ i, L i * posterior m t u w j i) =
    ∑ i, L i * predict m t u w i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← observationSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, postScale]

private theorem completeAverage (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (L : St → ℝ) :
    ∑ i, completeRHS m t L i u * w i =
      (∑ i, m.g u i t * w i) + ∑ i, L i * predict m t u w i := by
  simp only [completeRHS, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [predict, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

private theorem postPos (m : Model St Obs d N) (t : ℕ) (u : m.U)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) (j : Obs) (i : St) :
    0 ≤ posterior m t u.val w j i := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => mul_nonneg
      (mul_nonneg (m.q_nonneg i j) (m.P_nonneg _ u.property _ s i)) (hw s))
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem lowerStep (m : Model St Obs d N) (n : ℕ)
    (ih : ∀ w : Belief St, (∀ i, 0 ≤ w i) →
      ∑ i, completeStages m n i * w i ≤ beliefStages m n w)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) (u : m.U) :
    ∑ i, completeStages m (n+1) i * w i ≤
      bellmanRHS m (N-n) (beliefStages m n) w u.val := by
  apply le_trans (b := ∑ i, completeRHS m (N-n) (completeStages m n) i u.val * w i)
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (completeLe m n i u) (hw i))
  rw [completeAverage, ← average]
  unfold bellmanRHS
  apply add_le_add le_rfl
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (ih _ (postPos m (N-n) u w hw j)) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

private theorem lower (m : Model St Obs d N) (n : ℕ)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, completeStages m n i * w i ≤ beliefStages m n w := by
  induction n generalizing w with
  | zero => simp [completeStages, beliefStages]
  | succ n ih =>
    have : Nonempty m.U := m.U_nonempty.to_subtype
    rw [beliefStages]
    exact le_ciInf (lowerStep m n ih w hw)

private theorem chooseControl (m : Model St Obs d N) (n : ℕ)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) (u : m.U) :
    beliefStages m (n+1) w ≤ bellmanRHS m (N-n) (beliefStages m n) w u.val := by
  rw [beliefStages]
  apply ciInf_le
  refine ⟨∑ i, completeStages m (n+1) i * w i, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact lowerStep m n (lower m n) w hw v

private theorem mixPrediction (m : Model St Obs d N) (t : ℕ) (u : Control d)
    {I : Type v} [Fintype I] (a : I → ℝ) (w : I → Belief St) :
    (fun i => ∑ p : I × Obs, (a p.1 * l1 (z m t u (w p.1) p.2)) *
      posterior m t u (w p.1) p.2 i) =
    predict m t u (fun i => ∑ k, a k * w k i) := by
  funext i
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, postScale, ← Finset.mul_sum, observationSum]
  simp only [predict, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem mixCost {I : Type v} [Fintype I] (a : I → ℝ) (w : I → Belief St)
    (L : St → ℝ) :
    ∑ k, a k * (∑ i, L i * w k i) = ∑ i, L i * ∑ k, a k * w k i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

private theorem upper (m : Model St Obs d N) (n : ℕ) (I : Type v) [Fintype I]
    (a : I → ℝ) (ha : ∀ k, 0 ≤ a k) (w : I → Belief St) (hw : ∀ k i, 0 ≤ w k i) :
    ∑ k, a k * beliefStages m n (w k) ≤ openStages m n (fun i => ∑ k, a k * w k i) := by
  induction n generalizing I with
  | zero => simp [beliefStages, openStages]
  | succ n ih =>
    have : Nonempty m.U := m.U_nonempty.to_subtype
    rw [openStages]
    apply le_ciInf
    intro u
    apply le_trans (b := ∑ k, a k * bellmanRHS m (N-n) (beliefStages m n) (w k) u.val)
    · exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
        (chooseControl m n (w k) (hw k) u) (ha k))
    have hnext := ih (I × Obs)
      (fun p => a p.1 * l1 (z m (N-n) u.val (w p.1) p.2))
      (fun p => mul_nonneg (ha p.1) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      (fun p => posterior m (N-n) u.val (w p.1) p.2)
      (fun p => postPos m (N-n) u (w p.1) (hw p.1) p.2)
    rw [mixPrediction, Fintype.sum_prod_type] at hnext
    simp only [bellmanRHS, openRHS, mul_add, Finset.sum_add_distrib]
    apply add_le_add
    · exact (mixCost a w (fun i => m.g u.val i (N-n))).le
    · simpa only [Finset.mul_sum, mul_assoc] using hnext

theorem solution {St Obs : Type*} [Fintype St] [DecidableEq St] [Nonempty St]
    [Fintype Obs] [DecidableEq Obs] [Nonempty Obs]
    {d N : ℕ} [NeZero N] (m : Model St Obs d N) :
    ∀ t, 1 ≤ t → t ≤ N → ∀ w, IsBelief w → V m t w ≤ Vdouble m t w := by
  intro t _ _ w hw
  have h := upper m (N+1-t) PUnit (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => w) (fun _ => hw.1)
  simpa [V, Vdouble] using h
