-- Prove2me | solution 1 for KissingNumber.NegativeGraph.projective_one_exception_658
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-15T11:06:59.132626+00:00
-- url     : https://prove2.me/submissions/c84d9b29-306f-43a2-9030-cdfe12c1665d

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! The quartic moment bound via projection onto trace-free symmetric matrices.
This part uses the same projection calculation as the 21-point one-exception theorem. -/

open scoped BigOperators
set_option maxRecDepth 4096

namespace KissingNumber
namespace NegativeGraph

abbrev Axes := Fin 5 × Fin 5

noncomputable def dot {ι : Type} [Fintype ι] (a b : ι → ℝ) : ℝ := ∑ k, a k * b k

noncomputable def delta (a b : Fin 5) : ℝ := if a = b then 1 else 0

noncomputable def moment (x : Fin 5 → ℝ) (a : Axes) : ℝ :=
  x a.1 * x a.2 - delta a.1 a.2 / 5

lemma dot_moment (x y : Fin 5 → ℝ) (hx : dot x x = 1) (hy : dot y y = 1) :
    dot (moment x) (moment y) = (dot x y)^2 - 1/5 := by
  classical
  have hd (w : Fin 5 → ℝ) : (∑ a : Axes, delta a.1 a.2 * (w a.1 * w a.2)) = dot w w := by
    simp [Fintype.sum_prod_type, delta, dot]
  have hdd : (∑ a : Axes, delta a.1 a.2 * delta a.1 a.2) = (5 : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [delta]
  calc
    _ = (∑ a : Axes, (x a.1 * y a.1) * (x a.2 * y a.2)) -
        (∑ a : Axes, delta a.1 a.2 * (x a.1 * x a.2)) / 5 -
        (∑ a : Axes, delta a.1 a.2 * (y a.1 * y a.2)) / 5 +
        (∑ a : Axes, delta a.1 a.2 * delta a.1 a.2) / 25 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      unfold dot
      apply Finset.sum_congr rfl
      intro a _
      unfold moment
      ring
    _ = _ := by
      rw [hd, hd, hdd, hx, hy]
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, dot]
      ring

end NegativeGraph
end KissingNumber

/-! The degree-four zonal kernel in dimension five as an explicit Gram matrix. -/
open scoped BigOperators
namespace KissingNumber.NegativeGraph
noncomputable section
set_option maxHeartbeats 1200000
abbrev A5 := Fin 5
def hf (x : A5 → ℝ) (i j k l : A5) : ℝ :=
  x i*x j*x k*x l -
  (delta i j*x k*x l + delta i k*x j*x l + delta i l*x j*x k +
   delta j k*x i*x l + delta j l*x i*x k + delta k l*x i*x j)/9 +
  (delta i j*delta k l + delta i k*delta j l + delta i l*delta j k)/63

lemma dswap (i j : A5) : delta i j = delta j i := by simp [delta, eq_comm]

lemma hftrace (x : A5 → ℝ) (hx : dot x x = 1) (k l : A5) :
    ∑ i, hf x i i k l = 0 := by
  have h : ∑ i, x i*x i = 1 := hx
  have h' : (∑ i, delta i i) = 5 := by simp [delta]
  have hh (j : A5) : (∑ i, delta i j*x i) = x j := by simp [delta]
  have hd (a b : A5) : (∑ i, delta i a*delta i b) = delta a b := by simp [delta, eq_comm]
  have hw : (∑ i, delta k l*x i*x i) = delta k l := by
    simp only [mul_assoc, ← Finset.mul_sum, h, mul_one]
  unfold hf
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    hw, hd, hh, h, ← Finset.sum_mul, h']
  rw [dswap l k]
  ring

def hv (x : A5 → ℝ) (a : Axes × Axes) : ℝ :=
  hf x a.1.1 a.1.2 a.2.1 a.2.2

lemma hfeval (x y : A5 → ℝ) (hy : dot y y = 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, hf x i j k l * (y i*y j*y k*y l)) =
    dot x y ^ 4 - 2/3 * dot x y ^ 2 + 1/21 := by
  have h (i j k l : A5) : hf x i j k l * (y i*y j*y k*y l) =
      (x i*y i)*(x j*y j)*(x k*y k)*(x l*y l) -
      (delta i j*y i*y j*(x k*y k)*(x l*y l) +
       delta i k*y i*y k*(x j*y j)*(x l*y l) +
       delta i l*y i*y l*(x j*y j)*(x k*y k) +
       delta j k*y j*y k*(x i*y i)*(x l*y l) +
       delta j l*y j*y l*(x i*y i)*(x k*y k) +
       delta k l*y k*y l*(x i*y i)*(x j*y j))/9 +
      ((delta i j*y i*y j)*(delta k l*y k*y l) +
       (delta i k*y i*y k)*(delta j l*y j*y l) +
       (delta i l*y i*y l)*(delta j k*y j*y k))/63 := by unfold hf; ring
  have hyy : (∑ i, y i*y i) = 1 := hy
  have hxy : (∑ i, x i*y i) = dot x y := rfl
  have hd (i : A5) : (∑ j, delta i j*y i*y j) = y i*y i := by simp [delta]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    hd, hyy, hxy, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

def contract (x : A5 → ℝ) (p : A5 → A5 → A5 → A5 → ℝ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, hf x i j k l * p i j k l

lemma swap12 (x : A5 → ℝ) (p : A5 → A5 → A5 → A5 → ℝ) :
    contract x p = contract x (fun i j k l => p j i k l) := by
  unfold contract
  rw [Finset.sum_comm]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  congr 1
  unfold hf
  simp only [dswap]
  ring

lemma swap23 (x : A5 → ℝ) (p : A5 → A5 → A5 → A5 → ℝ) :
    contract x p = contract x (fun i j k l => p i k j l) := by
  unfold contract
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  iterate 3 (apply Finset.sum_congr rfl; intro _ _)
  congr 1
  unfold hf
  simp only [dswap]
  ring

lemma swap34 (x : A5 → ℝ) (p : A5 → A5 → A5 → A5 → ℝ) :
    contract x p = contract x (fun i j k l => p i j l k) := by
  unfold contract
  iterate 2 (apply Finset.sum_congr rfl; intro _ _)
  rw [Finset.sum_comm]
  iterate 2 (apply Finset.sum_congr rfl; intro _ _)
  congr 1
  unfold hf
  simp only [dswap]
  ring

lemma contract_trace (x : A5 → ℝ) (hx : dot x x = 1) (p : A5 → A5 → ℝ) :
    contract x (fun i j k l => delta i j * p k l) = 0 := by
  unfold contract
  have h (i j : A5) : (∑ k, ∑ l, hf x i j k l * (delta i j * p k l)) =
      if i = j then ∑ k, ∑ l, hf x i i k l * p k l else 0 := by
    by_cases hij : i = j <;> simp [delta,hij]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro k _
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hftrace x hx]

theorem dot_hv (x y : A5 → ℝ) (hx : dot x x = 1) (hy : dot y y = 1) :
    dot (hv x) (hv y) = dot x y ^ 4 - 2/3 * dot x y ^ 2 + 1/21 := by
  have h13 (p : A5 → A5 → ℝ) :
      contract x (fun i j k l => delta i k * p j l) = 0 := by
    rw [swap23]; exact contract_trace x hx p
  have h14 (p : A5 → A5 → ℝ) :
      contract x (fun i j k l => delta i l * p j k) = 0 := by
    rw [swap34]; exact h13 p
  have h23 (p : A5 → A5 → ℝ) :
      contract x (fun i j k l => delta j k * p i l) = 0 := by
    rw [swap12]; exact h13 p
  have h24 (p : A5 → A5 → ℝ) :
      contract x (fun i j k l => delta j l * p i k) = 0 := by
    rw [swap12]; exact h14 p
  have h34 (p : A5 → A5 → ℝ) :
      contract x (fun i j k l => delta k l * p i j) = 0 := by
    rw [swap23]; exact h24 p
  let p := fun i j => y i*y j
  calc
    _ = contract x (fun i j k l => y i*y j*y k*y l) -
        (contract x (fun i j k l => delta i j * p k l) +
         contract x (fun i j k l => delta i k * p j l) +
         contract x (fun i j k l => delta i l * p j k) +
         contract x (fun i j k l => delta j k * p i l) +
         contract x (fun i j k l => delta j l * p i k) +
         contract x (fun i j k l => delta k l * p i j))/9 +
        (contract x (fun i j k l => delta i j * delta k l) +
         contract x (fun i j k l => delta i k * delta j l) +
         contract x (fun i j k l => delta i l * delta j k))/63 := by
      simp only [dot, hv, Fintype.sum_prod_type, contract, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      iterate 4 (apply Finset.sum_congr rfl; intro _ _)
      unfold hf p
      ring
    _ = _ := by
      rw [contract_trace x hx p, h13 p, h14 p, h23 p, h24 p, h34 p,
          contract_trace x hx delta, h13 delta, h14 delta]
      simp only [contract, hfeval x y hy]
      ring

theorem quartic_frame_exact {ι : Type} [Fintype ι] (x : ι → A5 → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (w : ι → ℝ) :
    (∑ i, ∑ j, w i*w j*(dot (x i) (x j)^4 - dot (x i) (x j)^2/4)) =
      (∑ i, w i)^2/28 +
      5/12 * (∑ a, (∑ i, w i * moment (x i) a)^2) +
      (∑ a, (∑ i, w i * hv (x i) a)^2) := by
  have gram {α : Type} [Fintype α] (B : ι → α → ℝ) :
      (∑ a, (∑ i, w i * B i a)^2) = ∑ i, ∑ j, w i*w j*dot (B i) (B j) := by
    simp only [sq, Finset.sum_mul_sum]
    simp only [dot, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    iterate 2 (apply Finset.sum_congr rfl; intro _ _)
    ring
  rw [gram (fun i => moment (x i)), gram (fun i => hv (x i)),
      sq (∑ i, w i), Finset.sum_mul_sum]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [dot_moment _ _ (hx i) (hx j), dot_hv _ _ (hx i) (hx j)]
  ring

end
end KissingNumber.NegativeGraph


/-! Rounding and diagonal weights for a 21-line witness. -/
namespace KissingNumber.RowCharge
noncomputable section
set_option maxHeartbeats 800000

def s : ℝ := 0.250005
def price (t : ℝ) := (1+t)^2 - 1/32
def tilt (y : ℝ) := max (-0.2) (min 0.05 y)
def charge (y t : ℝ) :=
  (5/12:ℝ) * (1.853*(2-1.853) + 2*1.853*t)*y - 3/4*t^2

lemma grid {ι : Type} (A : Finset ι) (z : ι → ℝ) (h : ∀ i ∈ A, 0 ≤ z i ∧ z i ≤ s)
    (k : ℤ) : ((∑ i ∈ A, z i)-k*s)*((k+1)*s-(∑ i ∈ A, z i)) ≤
      ∑ i ∈ A, z i*(s-z i) := by
  classical
  induction A using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.sum_empty]
    rcases le_or_gt 0 k with hk|hk
    · have h0 : (0:ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonpos_of_nonpos_of_nonneg (by unfold s; linarith) (by unfold s; linarith)
    · have h0 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold s; linarith) (by unfold s; linarith)
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨hl,hu⟩ := h i (Finset.mem_insert_self _ _)
    have hA : ∀ j ∈ A, 0 ≤ z j ∧ z j ≤ s :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    rcases le_total (k*s) (∑ j ∈ A, z j) with hk|hk
    · linear_combination ih hA k + 2 * mul_nonneg hl (sub_nonneg.mpr hk)
    · have hb := ih hA (k-1)
      simp only [Int.cast_sub, Int.cast_one] at hb
      linear_combination hb + 2 * mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hk)

lemma price_pair (a b : ℝ) (ha : -0.2 ≤ a ∧ a ≤ 0.05) (hb : -0.2 ≤ b ∧ b ≤ 0.05) :
    price a + price b ≤ 2*(1+a)*(1+b) := by
  unfold price
  nlinarith [mul_nonneg (show 0 ≤ 0.25-a+b by linarith) (show 0 ≤ 0.25+a-b by linarith)]

lemma tilt_bounds (y : ℝ) : -0.2 ≤ tilt y ∧ tilt y ≤ 0.05 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma price_pos {t : ℝ} (h : -0.2 ≤ t) : 0 ≤ price t := by
  unfold price
  nlinarith [sq_nonneg (t+0.2)]

lemma middle (y : ℝ) (hl : -0.2 ≤ y) (hu : y ≤ 0.05) :
    0.00764 ≤ charge y y + price y * ((y+3.2-12*s)*(13*s-(y+3.2))) := by
  have h : 0 ≤ (y+0.2)^3 := pow_nonneg (by linarith) _
  have hg : 0 ≤ (y+0.2)^3 + 1.6*(y+0.2)^2 - 0.185417*(y+0.2) + 0.00562 := by
    nlinarith [sq_nonneg (y+0.2-0.185417/3.2)]
  have hp : 0 ≤ (0.05-y)*((y+0.2)^3 + 1.6*(y+0.2)^2 - 0.185417*(y+0.2) + 0.00562) :=
    mul_nonneg (sub_nonneg.mpr hu) hg
  have hp' : charge 0.05 0.05 ≤ charge y y + price y * ((y+0.2)*(0.05-y)) := by
    unfold charge price
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ y+0.2 by linarith)]
  have hh : (y+0.2)*(0.05-y) - 0.00001501 ≤ (y+3.2-12*s)*(13*s-(y+3.2)) := by
    unfold s; linarith
  have hprice : price y ≤ 1.1 := by unfold price; nlinarith
  unfold charge at *
  linarith [mul_le_mul_of_nonneg_left hh (price_pos hl)]

lemma row (y P : ℝ) (hP : 0 ≤ P) (hg : (y+3.2-12*s)*(13*s-(y+3.2)) ≤ P) :
    0.00764 ≤ charge y (tilt y) + price (tilt y)*P := by
  have h := mul_nonneg (price_pos (tilt_bounds y).1) hP
  rcases le_total y (-0.2) with hl|hl
  · have ht : tilt y = -0.2 := max_eq_left ((min_le_right _ _).trans hl)
    rw [ht] at h ⊢
    unfold charge; linarith
  rcases le_total 0.05 y with hu|hu
  · have ht : tilt y = 0.05 := by unfold tilt; rw [min_eq_left hu, max_eq_right (by norm_num)]
    rw [ht] at h ⊢
    unfold charge; linarith
  · have ht : tilt y = y := by unfold tilt; rw [min_eq_right hu, max_eq_right hl]
    rw [ht]
    exact (middle y hl hu).trans (add_le_add_right (mul_le_mul_of_nonneg_left hg (price_pos hl)) _)

end
end KissingNumber.RowCharge

namespace KissingNumber.RowCharge
open KissingNumber.NegativeGraph
noncomputable section
set_option maxHeartbeats 1500000

abbrev Idx := Fin 21
abbrev Family := Idx → Fin 5 → ℝ
def z (x : Family) (i j : Idx) := if i=j then (0:ℝ) else dot (x i) (x j)^2
def y (x : Family) (i : Idx) := (∑ j, z x i j)-3.2
def f (u : ℝ) := u*(u-1/4)

lemma mixed (x : Family) (hx : ∀ i, dot (x i) (x i) = 1) (w : Idx → ℝ) :
    (∑ a, (∑ i, w i * moment (x i) a) * (∑ j, moment (x j) a)) =
    ∑ i, w i * y x i := by
  have hi (i : Idx) : (∑ j, dot (moment (x i)) (moment (x j))) = y x i := by
    have h (j : Idx) : dot (moment (x i)) (moment (x j)) =
        z x i j + (if i = j then 1 else 0) - 1/5 := by
      rw [dot_moment _ _ (hx i) (hx j)]
      unfold z
      by_cases he : i=j
      · subst j; simp [hx]
      · simp [he]
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [y, Idx]; ring
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm, ← hi, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp only [dot, Finset.mul_sum, mul_assoc]

lemma tangent (x : Family) (hx : ∀ i, dot (x i) (x i) = 1) (t : Idx → ℝ) :
    (∑ i, charge (y x i) (t i)) ≤
      ∑ i, ∑ j, (1+t i)*(1+t j)*f (z x i j) := by
  let w := fun i => 1+t i
  let D := fun a => ∑ i, moment (x i) a
  let B := fun a => ∑ i, w i * moment (x i) a
  have hb : (∑ i, charge (y x i) (t i)) + (∑ i, 3/4*t i^2) ≤
      (5/12:ℝ) * ∑ a, (B a)^2 := by
    have h0 : (∑ a, D a * D a) = ∑ i, y x i := by
      simpa [D] using mixed x hx (fun _ => 1)
    have h1 : (∑ a, B a * D a) = ∑ i, w i*y x i := mixed x hx w
    calc
      _ = (5/12:ℝ)*(2*1.853*(∑ i, w i*y x i)-1.853^2*(∑ i, y x i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        unfold charge w; ring
      _ ≤ _ := by
        rw [← h0, ← h1]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum; intro a _
        nlinarith [sq_nonneg (B a - 1.853 * D a)]
  have hd : (∑ i, ∑ j, w i*w j*(dot (x i) (x j)^4 - dot (x i) (x j)^2/4)) =
      (∑ i, ∑ j, w i*w j*f (z x i j)) + (∑ i, 3/4*w i^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have he (j : Idx) : w i*w j*(dot (x i) (x j)^4 - dot (x i) (x j)^2/4) =
        w i*w j*f (z x i j) + (if i=j then 3/4*w i^2 else 0) := by
      unfold f z
      by_cases h : i=j
      · subst j; simp [hx]; ring
      · simp only [if_neg h]; ring
    simp [he,Finset.sum_add_distrib]
  have hw : (∑ i, 3/4*w i^2) ≤ (∑ i, w i)^2/28 + (∑ i, 3/4*t i^2) := by
    have he : (∑ i, 3/4*w i^2) = (∑ i, 3/4*t i^2) + 3/2*(∑ i, w i) - ∑ _i : Idx, (3/4:ℝ) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; unfold w; ring
    rw [he]; simp only [Finset.sum_const, Finset.card_univ, Idx, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    nlinarith [sq_nonneg ((∑ i, w i) - 21)]
  rw [quartic_frame_exact x hx w] at hd
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun a (_ : a ∈ Finset.univ) => sq_nonneg (∑ i, w i * hv (x i) a))
  unfold B at hb
  change _ ≤ ∑ i, ∑ j, w i*w j*f (z x i j)
  linarith only [hb,hd,hw,hn]
end
end KissingNumber.RowCharge

namespace KissingNumber.RowCharge
open KissingNumber.NegativeGraph
noncomputable section
set_option maxHeartbeats 1400000

def loss (u : ℝ) := max 0 (u*(s-u))
def excess (u : ℝ) := max 0 (f u)
def flag (m : Idx → Prop) [DecidablePred m] (i : Idx) : ℝ := if m i then 1 else 0

lemma ordinary (a b u : ℝ) (ha : -0.2 ≤ a ∧ a ≤ 0.05) (hb : -0.2 ≤ b ∧ b ≤ 0.05)
    (hl : 0 ≤ u) (hu : u ≤ s) :
    (1+a)*(1+b)*f u + (price a + price b)/2*loss u ≤ 0.0000014 := by
  have h : 0 ≤ u*(s-u) := mul_nonneg hl (sub_nonneg.mpr hu)
  have h1 := mul_le_mul_of_nonneg_right (price_pair a b ha hb) h
  have h2 : (1+a)*(1+b)*u ≤ 1.05*1.05*s := by
    have h3 : (1+a)*(1+b) ≤ 1.05*1.05 := by
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    exact mul_le_mul h3 hu hl (by norm_num)
  unfold loss f
  rw [max_eq_right h]
  unfold s at *
  linarith only [h1,h2]

lemma marked (u : ℝ) (hu : s < u) :
    (1+(-0.0735:ℝ))*(1+(-0.0735:ℝ))*f u +
    (price (-0.0735)+price (-0.0735))/2*loss u ≤
      0.0000014 + 0.9265^2 * excess u := by
  have h : u*(s-u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by unfold s at hu; linarith) (by linarith)
  unfold loss excess
  rw [max_eq_left h]
  linarith [le_max_right (0:ℝ) (f u)]

/-- A lower bound on the joint cost of all exceptional pairs in any 21-set. -/
theorem witness_budget (x : Family) (hx : ∀ i, dot (x i) (x i) = 1)
    (m : Idx → Prop) [DecidablePred m]
    (hm : ∀ i j, s < z x i j → m i) :
    0.1598 ≤ 0.0117 * (∑ i, flag m i) + 0.9265^2 *
      (∑ i, ∑ j, if s < z x i j then excess (z x i j) else 0) := by
  let t := fun i => if m i then (-0.0735:ℝ) else tilt (y x i)
  let L := fun i j => loss (z x i j)
  let U := fun i j => if s < z x i j then excess (z x i j) else 0
  have ht (i : Idx) : -0.2 ≤ t i ∧ t i ≤ 0.05 := by
    unfold t; split
    · norm_num
    · exact tilt_bounds _
  have hz (i j : Idx) : 0 ≤ z x i j := by
    unfold z; split
    · exact le_rfl
    · exact sq_nonneg _
  have hs (i j : Idx) : z x i j = z x j i := by
    unfold z
    have hh : dot (x i) (x j) = dot (x j) (x i) := by
      unfold dot
      apply Finset.sum_congr rfl; intro _ _
      exact mul_comm _ _
    rw [hh]; simp [eq_comm]
  have lower (i : Idx) :
      0.00764 - 0.0117 * flag m i ≤ charge (y x i) (t i) + price (t i)*(∑ j, L i j) := by
    by_cases h : m i
    · have hn := mul_nonneg (price_pos (ht i).1) (Finset.sum_nonneg
        (s := Finset.univ) (fun j _ => show 0 ≤ L i j from le_max_left _ _))
      simp only [flag,t,if_pos h] at hn ⊢
      unfold charge; linarith
    · simp only [flag,t,if_neg h,mul_zero,sub_zero]
      apply row
      · exact Finset.sum_nonneg (fun j _ => le_max_left _ _)
      · have g := grid Finset.univ (z x i) (fun j _ => ⟨hz i j,
          le_of_not_gt (fun h' => h (hm i j h'))⟩) 12
        norm_num at g
        unfold y
        rw [sub_add_cancel]
        apply le_trans _ (le_trans g (Finset.sum_le_sum (fun j _ => show
          z x i j*(s-z x i j) ≤ L i j from le_max_right _ _)))
        exact le_of_eq (by ring)
  have upper (i j : Idx) :
      (1+t i)*(1+t j)*f (z x i j) + (price (t i)+price (t j))/2*L i j ≤
        0.0000014 + 0.9265^2*U i j := by
    by_cases h : s < z x i j
    · have hj := hm j i (by rw [hs j i]; exact h)
      simp only [t,U,L,if_pos h,if_pos hj,if_pos (hm i j h)]
      exact marked _ h
    · simp only [U,if_neg h,mul_zero,add_zero]
      exact ordinary _ _ _ (ht i) (ht j) (hz i j) (le_of_not_gt h)
  have he : (∑ i, ∑ j, (price (t i)+price (t j))/2*L i j) =
      ∑ i, price (t i)*(∑ j, L i j) := by
    have hh : (∑ i, ∑ j, price (t j)*L i j) = ∑ i, ∑ j, price (t i)*L i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      unfold L; rw [hs j i]
    simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,hh,
      Finset.mul_sum]
    ring
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => upper i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Idx, nsmul_eq_mul] at h1 h2
  rw [he] at h2
  change _ ≤ _ + 0.9265^2 * (∑ i, ∑ j, U i j)
  simp only [Finset.mul_sum]
  have h3 := tangent x hx t
  norm_num at h1 h2
  linarith only [h1,h2,h3]

end
end KissingNumber.RowCharge

namespace KissingNumber.RowCharge
open KissingNumber.NegativeGraph
set_option maxHeartbeats 1000000

theorem one_exception_gt_658 (x : Family) (hx : ∀ i, dot (x i) (x i) = 1)
    (p r : Idx) (hpr : p ≠ r)
    (h : ∀ i j, i ≠ j → (i ≠ p ∨ j ≠ r) → (i ≠ r ∨ j ≠ p) →
      |dot (x i) (x j)| ≤ 1/2 + 1/250000) :
    0.658 < |dot (x p) (x r)| := by
  apply lt_of_not_ge; intro he
  have hm (i j : Idx) (hg : s < z x i j) : (i=p ∧ j=r) ∨ (i=r ∧ j=p) := by
    by_cases hij : i=j
    · simp [z,hij,s] at hg; norm_num at hg
    by_contra hn
    rw [z,if_neg hij,← sq_abs] at hg
    have hb := pow_le_pow_left₀ (abs_nonneg _) (h i j hij (not_and_or.mp (not_or.mp hn).1)
      (not_and_or.mp (not_or.mp hn).2)) 2
    unfold s at hg; linarith
  have hmain := witness_budget x hx (fun i => i=p ∨ i=r) (by
    intro i j hg; rcases hm i j hg with h'|h'
    · exact Or.inl h'.1
    · exact Or.inr h'.1)
  have hcount : (∑ i, flag (fun i => i=p ∨ i=r) i) = 2 := by
    have hi (i : Idx) : flag (fun i => i=p ∨ i=r) i =
        (if i=p then 1 else 0) + (if i=r then 1 else 0) := by
      by_cases hp : i=p
      · subst i; simp [flag,hpr]
      · simp [flag,hp]
    simp [hi,Finset.sum_add_distrib]; norm_num
  have hex : excess (dot (x p) (x r)^2) ≤ 0.079217 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hsq
    unfold excess f
    apply max_le (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ dot (x p) (x r)^2 + 0.658^2 - 1/4 by
      nlinarith [sq_nonneg (dot (x p) (x r))])]
  let B := fun i j : Idx => if i=p ∧ j=r then (0.079217:ℝ) else 0
  have hB : (∑ i, ∑ j, B i j) = 0.079217 := by
    have hi (i : Idx) : (∑ j, B i j) = if i=p then 0.079217 else 0 := by
      by_cases hp : i=p <;> simp [B,hp]
    simp [hi]
  have hbound (i j : Idx) :
      (if s < z x i j then excess (z x i j) else 0) ≤ B i j + B j i := by
    split
    next hg =>
      rcases hm i j hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa [B,z,hpr,hpr.symm] using hex
      · have hs : dot (x i) (x j) = dot (x j) (x i) := by
          unfold dot; apply Finset.sum_congr rfl; intro _ _; exact mul_comm _ _
        simpa [B,z,hpr,hpr.symm,hs] using hex
    next =>
      unfold B; split <;> split <;> norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound i j))
  have hB' : (∑ i, ∑ j, B j i) = 0.079217 := by rw [Finset.sum_comm,hB]
  simp only [Finset.sum_add_distrib,hB,hB'] at hsum
  rw [hcount] at hmain
  linarith only [hmain,hsum]
end KissingNumber.RowCharge

theorem solution (x : Fin 21 → Fin 5 → ℝ)
    (hx : ∀ i, (∑ k, x i k * x i k) = 1) (p r : Fin 21) (hpr : p ≠ r)
    (h : ∀ i j, i ≠ j → (i ≠ p ∨ j ≠ r) → (i ≠ r ∨ j ≠ p) →
      |∑ k, x i k * x j k| ≤ 1/2 + 1/250000) :
    658/1000 < |∑ k, x p k * x r k| := by
  have hcut := KissingNumber.RowCharge.one_exception_gt_658 x hx p r hpr h
  unfold KissingNumber.NegativeGraph.dot at hcut
  linarith only [hcut]

#print axioms solution
