-- Prove2me | solution 1 for DynThreshRD.sparse_empirical_score
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:31:24.852597+00:00
-- url     : https://prove2.me/submissions/815f5312-29db-4948-956a-2fd6ddf6cfc6

import Theorems.hex_71.hex_20.Thm_DynThreshRD_sparse_local_response
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology
noncomputable section
open Classical
private def avg {n : ℕ} (F : Fin n → ℝ) := (1/(n:ℝ))*∑ l, F l
private lemma avg_add {n : ℕ} (f g : Fin n → ℝ) :
    avg (fun l => f l + g l) = avg f + avg g := by simp [avg,Finset.sum_add_distrib,mul_add]
private lemma avg_center {n : ℕ} (f x : Fin n → ℝ) (v : ℝ) :
    avg (fun l => f l * (x l-v)) = avg (fun l => f l*x l) - v*avg f := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]; ring
private lemma center_zero {n : ℕ} (w x : Fin n → ℝ) (hn : 0<n) (hw : ∀ l, 0 ≤ w l) :
    avg (fun l => w l*(x l-avg (fun j => w j*x j) / avg w)) = 0 := by
  rw [avg_center]
  by_cases h : avg w = 0
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hz (l : Fin n) : w l = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp
      ((mul_eq_zero.mp h).resolve_left (one_div_ne_zero hn')) l (mem_univ _)
    simp [avg,hz]
  · field_simp [h] <;> ring
private lemma hk (h : ℝ) (hh : 0<h) (z : EReal) : 0 ≤ Kh triangle h 0 z := by
  unfold Kh kw; split_ifs <;> apply div_nonneg _ hh.le
  · exact le_rfl
  · exact le_max_left _ _

theorem solution (k : ℕ) :
    ∀ᵐ D ∂sampleLaw model 0 (size k), ∀ i : Fin 3,
    (width (epoch k)^2)⁻¹ * vemp (1/2) 0 triangle (width (epoch k)) (size k) .Y D i =
      empiricalMoment D (epoch k) false (some i) -
        empiricalMoment D (epoch k) false none *
        (empiricalMoment D (epoch k) false (some i) + empiricalMoment D (epoch k) true (some i)) /
        (empiricalMoment D (epoch k) false none + empiricalMoment D (epoch k) true none) := by
  filter_upwards [sparse_local_response k] with D HD
  intro i
  let t := epoch k
  let h := width t
  have hh : 0<h := pow_pos (by norm_num) _
  have hn : 0<size k := pow_pos (by decide) _
  let W (p : ℕ) (l : Fin (size k)) := Kh triangle h 0 (Zt (D l) p)
  let X (p : ℕ) (l : Fin (size k)) := Xreg h 0 (D l) p i
  let bar (p : ℕ) := Xbar 0 triangle h D p i
  let Y (p : ℕ) (l : Fin (size k)) := Gam (1/2) (size k) .Y (D l) p
  let score (p : ℕ) := avg (fun l => (1/2:ℝ)^p * W p l * (X p l-bar p) * Y p l)
  have hsum : vemp (1/2) 0 triangle h (size k) .Y D i = ∑ p ∈ range (size k+1), score p := by
    unfold vemp; rw [Finset.sum_comm,Finset.mul_sum]; rfl
  have rest (p : ℕ) (hp : p ≤ size k) (hne : p ≠ t) : score p = 0 := by
    let v : ℝ := if active p then (width p)⁻¹ else 0
    have he (l : Fin (size k)) : (1/2:ℝ)^p * W p l * (X p l-bar p) * Y p l =
        ((1/2:ℝ)^p*v)*(W p l*(X p l-bar p)) := by
      by_cases hz : W p l = 0
      · simp [hz]
      · have hy : Y p l = v := by simpa only [if_neg (show p ≠ epoch k from hne)] using HD l p hp hz
        rw [hy]; ring
    have hcent : avg (fun l => W p l*(X p l-bar p)) = 0 := center_zero _ _ hn (fun l => hk h hh _)
    change avg _ = 0; simp_rw [he]
    unfold avg at hcent ⊢; rw [←Finset.mul_sum]; linear_combination ((1/2:ℝ)^p*v)*hcent
  have ht : t ≤ size k := (Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ 5*t))
  have hs : vemp (1/2) 0 triangle h (size k) .Y D i = score t := by
    rw [hsum,Finset.sum_eq_single_of_mem t (mem_range.mpr (by omega)) (fun p hp hn => rest p (by have := mem_range.mp hp; omega) hn)]
  let tag (l : Fin (size k)) := ⌊Yt (D l) 0⌋₊
  let G (b : Bool) (l : Fin (size k)) := if tag l = groupLabel t b then W t l else 0
  let m (b : Bool) (q : Option (Fin 3)) := empiricalMoment D t b q
  have weight_q (b : Bool) (q : Option (Fin 3)) :
      avg (fun l => G b l * q.elim 1 (Xreg h 0 (D l) t)) = h^2 * m b q := by
    have he (l : Fin (size k)) : G b l * q.elim 1 (Xreg h 0 (D l) t) = h^2 * unitMoment t b q (D l) := by
      dsimp only [G,unitMoment,tag,W,h]
      split_ifs <;> field_simp [show width t ≠ 0 from hh.ne'] <;> ring
    simp only [avg,m,empiricalMoment,he,← Finset.mul_sum]; ring
  have wg (b : Bool) : avg (G b) = h^2*m b none := by simpa only [Option.elim_none,mul_one] using weight_q b none
  have wx (b : Bool) : avg (fun l => G b l * X t l) = h^2*m b (some i) := weight_q b (some i)
  have disj : groupLabel t false ≠ groupLabel t true := by simp [groupLabel]
  have here (l : Fin (size k)) (hw : W t l ≠ 0) :
      (tag l = groupLabel t false ∨ tag l = groupLabel t true) ∧
      Y t l = if tag l = groupLabel t false then h⁻¹ else 0 := by
    simpa only [if_pos (show t=epoch k from rfl)] using HD l t ht hw
  have addG (l : Fin (size k)) : G false l + G true l = W t l := by
    unfold G
    by_cases hw : W t l = 0
    · simp [hw]
    · rcases (here l hw).1 with h0|h1
      · rw [if_pos h0,if_neg (fun H => disj (h0.symm.trans H)),add_zero]
      · rw [if_neg (fun H => disj (H.symm.trans h1)),if_pos h1,zero_add]
  have bd : avg (W t) = h^2 * (m false none+m true none) := by
    conv_lhs => arg 1; ext l; rw [←addG l]
    rw [avg_add,wg,wg]; ring
  have bn : avg (fun l => W t l*X t l) = h^2 * (m false (some i)+m true (some i)) := by
    simp_rw [←addG,add_mul]; rw [avg_add,wx,wx]; ring
  have bar_eq : bar t = (m false (some i)+m true (some i))/(m false none+m true none) := by
    change avg (fun l => W t l*X t l) / avg (W t) = _
    rw [bd,bn,mul_div_mul_left _ _ (pow_ne_zero 2 hh.ne')]
  have rel (l : Fin (size k)) : (1/2:ℝ)^t * W t l * (X t l-bar t) * Y t l = G false l * (X t l-bar t) := by
    by_cases hw : W t l = 0
    · simp [G,hw]
    · rw [(here l hw).2]
      unfold G; split_ifs
      · change h * _ * _ * h⁻¹ = _; field_simp [hh.ne']
      · ring
  change (h^2)⁻¹ * vemp (1/2) 0 triangle h (size k) .Y D i = _
  rw [hs]; dsimp only [score]; simp_rw [rel]
  rw [avg_center,wx,wg,bar_eq]
  change _ = m false (some i) - m false none * (m false (some i)+m true (some i))/(m false none+m true none)
  field_simp [hh.ne'] <;> ring
