-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.simultaneous_center_of_pointwise_residual
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T00:32:43.712149+00:00
-- url     : https://prove2.me/submissions/214b6f66-0934-431f-8870-b41bb675ba09

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Finset Set Metric
open scoped BigOperators

private def edge (a b : Fin 3) : ℤ :=
  if a = 1 ∧ b = 2 then 1 else if a = 2 ∧ b = 1 then -1 else 0

private theorem curl {a b c d k : Fin 3}
    (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k) (hd : d ≠ k) :
    edge a b + edge b c = edge a d + edge d c := by
  revert ha hb hc hd
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem square_cover (n : ℕ) (f : ℕ → ℕ → Fin 3)
    (left : ∀ j ≤ n, f 0 j ≠ 0)
    (right : ∀ j ≤ n, f n j = 0)
    (bottom : ∀ i ≤ n, f i 0 ≠ 1)
    (top : ∀ i ≤ n, f i n ≠ 2)
    (miss : ∀ i < n, ∀ j < n, ∃ k, f i j ≠ k ∧ f (i+1) j ≠ k ∧
      f (i+1) (j+1) ≠ k ∧ f i (j+1) ≠ k) : False := by
  let h := fun i j => edge (f i j) (f (i+1) j)
  let v := fun i j => edge (f i j) (f i (j+1))
  have flux (i j : ℕ) (hi : i < n) (hj : j < n) :
      h i j - h i (j+1) = v i j - v (i+1) j := by
    obtain ⟨_, ha,hb,hc,hd⟩ := miss i hi j hj
    unfold h v
    linarith only [curl ha hb hc hd]
  have row (j : ℕ) (hj : j < n) :
      (∑ i ∈ range n, h i j) - (∑ i ∈ range n, h i (j+1)) =
        (if f 0 (j+1) = 2 then (1:ℤ) else 0) - (if f 0 j = 2 then 1 else 0) := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range n, (v i j - v (i+1) j) := by
        exact sum_congr rfl (fun i hi => flux i j (mem_range.mp hi) hj)
      _ = v 0 j - v n j := Finset.sum_range_sub' (fun i => v i j) n
      _ = _ := by
        unfold v
        rw [right j hj.le,right (j+1) hj]
        have aux (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) :
            edge a b - edge 0 0 =
              (if b = 2 then (1:ℤ) else 0) - (if a = 2 then 1 else 0) := by
          revert ha hb
          fin_cases a <;> fin_cases b <;> decide
        exact aux _ _ (left j hj.le) (left (j+1) hj)
  have same (j : ℕ) (hj : j ≤ n) :
      (∑ i ∈ range n, h i j) + (if f 0 j = 2 then (1:ℤ) else 0) = 1 := by
    induction j with
    | zero =>
      have bot : (∑ i ∈ range n, h i 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        simp [h, edge, bottom i (mem_range.mp hi).le, bottom (i+1) (mem_range.mp hi)]
      have e : f 0 0 = 2 := by
        have a := left 0 (Nat.zero_le _)
        have b := bottom 0 (Nat.zero_le _)
        omega
      simp [bot,e]
    | succ j ih =>
      linarith only [row j hj, ih (Nat.le_of_succ_le hj)]
  have above : (∑ i ∈ range n, h i n) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [h, edge, top i (mem_range.mp hi).le, top (i+1) (mem_range.mp hi)]
  have bad := same n le_rfl
  simp [above,top 0 (Nat.zero_le n)] at bad

private theorem square_choice (f : Fin 3 → ℝ × ℝ → ℝ) (M : ℝ)
    (hf : ∀ i, Continuous (f i))
    (good : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∃ i, f i (x,y) ≤ M)
    (left : ∀ y ∈ Icc (0:ℝ) 1, f 0 (0,y) ≤ M)
    (right : ∀ y ∈ Icc (0:ℝ) 1, ∀ i : Fin 3, i ≠ 0 → f i (1,y) ≤ M)
    (bottom : ∀ x ∈ Icc (0:ℝ) 1, f 1 (x,0) ≤ M)
    (top : ∀ x ∈ Icc (0:ℝ) 1, f 2 (x,1) ≤ M) :
    ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, ∀ i, f i (x,y) ≤ M := by
  classical
  by_contra! bad
  let W := fun i => ⋃ j, {p | f i p < f j p}
  have op (i) : IsOpen (W i) := isOpen_iUnion (fun j => isOpen_lt (hf i) (hf j))
  have cover : (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ⊆ ⋃ i, W i := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := good x hx y hy
    obtain ⟨j,hj⟩ := bad x hx y hy
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,lt_of_le_of_lt hi hj⟩⟩
  obtain ⟨δ,hδ,hball⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc) op cover
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let t := fun i : ℕ => (i:ℝ)/((n:ℝ)+1)
  have pos : 0 < (n:ℝ)+1 := by positivity
  have t0 : t 0 = 0 := by simp [t]
  have t1 : t (n+1) = 1 := by simp [t,ne_of_gt pos]
  have ht (i : ℕ) (hi : i ≤ n+1) : t i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity, (div_le_one pos).mpr ?_⟩
    exact_mod_cast hi
  have near (i : ℕ) : dist (t (i+1)) (t i) < δ := by
    rw [Real.dist_eq]
    have sub : t (i+1)-t i = 1/((n:ℝ)+1) := by
      unfold t
      push_cast
      ring
    rw [sub,abs_of_pos (by positivity)]
    exact hn
  have ex (i j : ℕ) : ∃ k, ∀ l, f l (t i,t j) ≤ f k (t i,t j) := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
      (fun l => f l (t i,t j)) Finset.univ_nonempty
    exact ⟨k,fun l => hk l (mem_univ _)⟩
  choose label best using ex
  have loses (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) :
      M < f (label i j) (t i,t j) := by
    obtain ⟨l,hl⟩ := bad _ (ht i hi) _ (ht j hj)
    exact lt_of_lt_of_le hl (best i j l)
  apply square_cover (n+1) label
  · intro j hj e
    have h := loses 0 j (Nat.zero_le _) hj
    rw [e,t0] at h
    exact (left _ (ht j hj)).not_gt h
  · intro j hj
    by_contra ne
    have h := loses (n+1) j le_rfl hj
    rw [t1] at h
    exact (right _ (ht j hj) _ ne).not_gt h
  · intro i hi e
    have h := loses i 0 hi (Nat.zero_le _)
    rw [e,t0] at h
    exact (bottom _ (ht i hi)).not_gt h
  · intro i hi e
    have h := loses i (n+1) hi le_rfl
    rw [e,t1] at h
    exact (top _ (ht i hi)).not_gt h
  · intro i hi j hj
    obtain ⟨k,hk⟩ := hball (t i,t j) ⟨ht i hi.le, ht j hj.le⟩
    have missing (a b : ℕ) (ha : dist (t a) (t i) < δ) (hb : dist (t b) (t j) < δ) :
        label a b ≠ k := by
      intro e
      have d : (t a,t b) ∈ ball (t i,t j) δ := by
        rw [mem_ball,Prod.dist_eq]
        exact max_lt ha hb
      obtain ⟨l,hl⟩ := mem_iUnion.mp (hk d)
      have le := best a b l
      rw [e] at le
      exact le.not_gt hl
    have a : dist (t i) (t i) < δ := by simpa using hδ
    have b : dist (t j) (t j) < δ := by simpa using hδ
    exact ⟨k,missing _ _ a b,missing _ _ (near i) b,
      missing _ _ (near i) (near j),missing _ _ a (near j)⟩

private theorem side_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (hb : 0 < β) (hb1 : β ≤ 1)
    (F G : E) (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) :
    let U := x • F + y • G
    ‖F+G-(β / max β ‖U‖) • U‖ ≤ 2-β := by
  intro U
  let r := β / max β ‖U‖
  have h : 0 < max β ‖U‖ := lt_of_lt_of_le hb (le_max_left _ _)
  have h1 : ‖U‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hx,Real.norm_of_nonneg hy]
    linarith only [hs,mul_le_mul_of_nonneg_left hF hx,mul_le_mul_of_nonneg_left hG hy]
  have low : β ≤ r := (le_div_iff₀ h).mpr
    ((mul_le_mul_of_nonneg_left (max_le hb1 h1) hb.le).trans (le_of_eq (mul_one _)))
  have high : r ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) h.le
  have r0 := hb.le.trans low
  have a : 0 ≤ 1-r*x := sub_nonneg.mpr
    (mul_le_one₀ high hx (by linarith only [hy,hs]))
  have b : 0 ≤ 1-r*y := sub_nonneg.mpr
    (mul_le_one₀ high hy (by linarith only [hx,hs]))
  have eq : F+G-r • U = (1-r*x) • F + (1-r*y) • G := by
    unfold U
    rw [smul_add,← mul_smul,← mul_smul,sub_smul,sub_smul,one_smul,one_smul]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg a,Real.norm_of_nonneg b]
  linarith only [low,congrArg (r*·) hs,mul_le_mul_of_nonneg_left hF a,
    mul_le_mul_of_nonneg_left hG b]

theorem solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (hb : 0 < β) (hb1 : β ≤ 1)
    (F G H : E) (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1) (hH : ‖H‖ ≤ 1)
    (pointwise : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 →
      let U := x • F + y • G + z • H
      let B := (β / max β ‖U‖) • U
      ‖G+H-B‖ ≤ 2-β ∨ ‖F+H-B‖ ≤ 2-β ∨ ‖F+G-B‖ ≤ 2-β) :
    ∃ B : E, ‖B‖ ≤ β ∧ ‖G+H-B‖ ≤ 2-β ∧ ‖F+H-B‖ ≤ 2-β ∧ ‖F+G-B‖ ≤ 2-β := by
  let U : ℝ × ℝ → E := fun p => p.1 • F + ((1-p.1)*p.2) • G + ((1-p.1)*(1-p.2)) • H
  let B := fun p => (β / max β ‖U p‖) • U p
  have pos (p) : 0 < max β ‖U p‖ := lt_of_lt_of_le hb (le_max_left _ _)
  have uc : Continuous U := by unfold U; fun_prop
  have bc : Continuous B :=
    (continuous_const.div (continuous_const.max uc.norm) (fun p => (pos p).ne')).smul uc
  let pair : Fin 3 → E := fun i => if i = 0 then G+H else if i = 1 then F+H else F+G
  let f := fun i p => ‖pair i - B p‖
  have fc (i) : Continuous (f i) := (continuous_const.sub bc).norm
  have good (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ∃ i, f i (x,y) ≤ 2-β := by
    have he := pointwise x ((1-x)*y) ((1-x)*(1-y)) hx.1
      (mul_nonneg (sub_nonneg.mpr hx.2) hy.1)
      (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)) (by ring)
    rcases he with he|he|he
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩
    · exact ⟨2,he⟩
  have left (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : f 0 (0,y) ≤ 2-β := by
    simpa [f,B,U,pair] using side_control β hb hb1 G H hG hH y (1-y) hy.1
      (sub_nonneg.mpr hy.2) (by ring)
  have right (y : ℝ) (_ : y ∈ Icc (0:ℝ) 1) (i : Fin 3) (hi : i ≠ 0) :
      f i (1,y) ≤ 2-β := by
    fin_cases i
    · exact (hi rfl).elim
    · simpa [f,B,U,pair] using side_control β hb hb1 F H hF hH 1 0
        zero_le_one le_rfl (by ring)
    · simpa [f,B,U,pair] using side_control β hb hb1 F G hF hG 1 0
        zero_le_one le_rfl (by ring)
  have bottom (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f 1 (x,0) ≤ 2-β := by
    simpa [f,B,U,pair] using side_control β hb hb1 F H hF hH x (1-x) hx.1
      (sub_nonneg.mpr hx.2) (by ring)
  have top (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f 2 (x,1) ≤ 2-β := by
    simpa [f,B,U,pair] using side_control β hb hb1 F G hF hG x (1-x) hx.1
      (sub_nonneg.mpr hx.2) (by ring)
  obtain ⟨x,_,y,_,ok⟩ := square_choice f (2-β) fc good left right bottom top
  refine ⟨B (x,y),?_,ok 0,ok 1,ok 2⟩
  unfold B
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hb.le (pos _).le)]
  exact (mul_le_mul_of_nonneg_left (le_max_right β ‖U (x,y)‖)
    (div_nonneg hb.le (pos _).le)).trans (le_of_eq (div_mul_cancel₀ β (pos _).ne'))

