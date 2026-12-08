-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.pair_coordinate_vector_restricted_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:48:41.766817+00:00
-- url     : https://prove2.me/submissions/f49e7a7a-85db-4867-b9ae-64eb3321ff5d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Theorems.hex_52.hex_f4.Thm_Noba2018_Periodic_Bridges_pair_increment_vector_restricted_law
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s : ℝ≥0) (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) (n : ℕ) :
    (P.restrict A).map (fun w (i : Fin n) =>
      (L.X (s+t (i+1)) w-L.X s w,count T (s+t (i+1)) w-count T s w)) =
    P A • P.map (fun w (i : Fin n) => (L.X (t (i+1)) w,count T (t (i+1)) w)) := by
  let N := count T
  have hnmono (w : Ω) : Monotone (fun u => N u w) := by
    intro u v huv
    by_contra! h
    exact (Nat.not_lt_of_ge le_rfl) ((hCount w (N v w) v).1
      (((hCount w (N v w) u).2 h).trans huv))
  let diff (u : ℝ≥0) (w : Ω) (j : Fin n) : ℝ × ℕ :=
    (L.X (u+t (j+1)) w-L.X (u+t j) w,N (u+t (j+1)) w-N (u+t j) w)
  let agg (z : Fin n → ℝ × ℕ) (i : Fin n) : ℝ × ℕ :=
    ∑ j ∈ Finset.range (i.val+1), (if hj : j < n then z ⟨j,hj⟩ else 0)
  have hm : Measurable agg := by
    refine measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun j _ => ?_
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hmX (u : ℝ≥0) : Measurable (L.X u) := (L.adapted u).mono (𝓕.le u) le_rfl
  have hmN (u : ℝ≥0) : Measurable (N u) := hT.2.2.2.2.1.measurable
  have hmD (u : ℝ≥0) : Measurable (diff u) :=
    measurable_pi_lambda _ fun i => ((hmX _).sub (hmX _)).prodMk ((hmN _).sub (hmN _))
  have hSum (u : ℝ≥0) (w : Ω) (k : ℕ) (hk : k ≤ n) :
      ∑ j ∈ Finset.range k, (if hj : j < n then diff u w ⟨j,hj⟩ else 0) =
        (L.X (u+t k) w-L.X u w,N (u+t k) w-N u w) := by
    induction k with
    | zero => simp [ht0]; rfl
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ,ih hkn.le,dif_pos hkn]
      change (L.X (u+t k) w-L.X u w+(L.X (u+t (k+1)) w-L.X (u+t k) w),
        N (u+t k) w-N u w+(N (u+t (k+1)) w-N (u+t k) w)) = _
      have h₁ : N u w ≤ N (u+t k) w := hnmono w (by simp)
      have h₂ : N (u+t k) w ≤ N (u+t (k+1)) w := hnmono w (add_le_add_right (ht k.le_succ) _)
      congr 1
      · ring
      · omega
  have H (u : ℝ≥0) (w : Ω) (i : Fin n) :
      agg (diff u w) i = (L.X (u+t (i+1)) w-L.X u w,N (u+t (i+1)) w-N u w) :=
    hSum u w (i+1) i.isLt
  have law : (P.restrict A).map (diff s) = P A • P.map (diff 0) := by
    simpa only [diff,N,zero_add] using Noba2018.Periodic.Bridges.pair_increment_vector_restricted_law
      L r T hT hCount s t ht A hA n
  have law' := congrArg (Measure.map agg) law
  rw [Measure.map_map hm (hmD s),Measure.map_smul,Measure.map_map hm (hmD 0)] at law'
  have h0 (w : Ω) : N 0 w = 0 := congrFun hT.2.2.2.1.start_zero w
  have Hs : agg ∘ diff s = fun w (i : Fin n) =>
      (L.X (s+t (i+1)) w-L.X s w,N (s+t (i+1)) w-N s w) := by
    funext w i
    exact H s w i
  have H0 : agg ∘ diff 0 = fun w (i : Fin n) =>
      (L.X (t (i+1)) w,N (t (i+1)) w) := by
    funext w i
    exact (H 0 w i).trans (by simp only [zero_add,L.X_zero,h0,sub_zero,Nat.sub_zero])
  rw [Hs,H0] at law'
  exact law'
