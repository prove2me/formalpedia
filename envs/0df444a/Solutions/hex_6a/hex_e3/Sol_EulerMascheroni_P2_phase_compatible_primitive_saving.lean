-- Prove2me | solution 1 for EulerMascheroni.P2.phase_compatible_primitive_saving
-- status  : ACCEPTED   (disprove)
-- author  : @soup
-- created : 2026-12-18T12:36:24.37984+00:00
-- url     : https://prove2.me/submissions/43add0a6-f58e-4715-b0c5-dd4681b67c49

import Definitions.hex_dd.hex_6e.Def_eulerMascheroni_p2PrimitiveNormalization
import Mathlib
open Filter Topology
open EulerMascheroni.P2

/-!
The Padé obstruction uses the two strings of coefficients `q k` and `q k * h k`,
where `q k = coefficient n k` and `h k = 5 H k - 2 H (n+k) - 2 H (n-k)`.
For a common shift allowance r the weight is
`((n+k-r)!/(n+r-k)!)^2/(k!)^5`.  The polynomial pair (A,B) represents
this weight times `h_r k * A(k) + B(k)`.  Keeping *both* components is
essential: upon backward translation the second one acquires a derivative.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace PS6ae

theorem coefficient_nonneg (n k : ℕ) : 0 ≤ coefficient n k := by
  unfold coefficient; positivity

theorem Q_pos (n : ℕ) : 0 < Q n := by
  unfold Q
  rw [Finset.sum_range_succ']
  have h0 : coefficient n 0 = 1 := by simp [coefficient]
  rw [h0]
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range n) => coefficient_nonneg n (k+1))
  linarith

theorem primitiveQ_pos (n : ℕ) : 0 < primitiveQ n := (P n / Q n).den_pos

/-- The precise shape a disproof must take. -/
theorem not_primitiveSaving_iff : ¬ PrimitiveSaving ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1/2 : ℝ) ≤ |Real.sin (phase (n+1))| →
        ε ≤ primitiveScale (n+1) * fModel (n+1) := by
  unfold PrimitiveSaving
  push Not
  rfl

/-- A sufficient (unconditional-in-phase) criterion for disproof. -/
theorem not_primitiveSaving_of_eventually_ge (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → ε ≤ primitiveScale (n+1) * fModel (n+1)) :
    ¬ PrimitiveSaving :=
  not_primitiveSaving_iff.mpr ⟨ε, hε, N, fun n hn _ => h n hn⟩

open Polynomial Finset
abbrev Pol := ℚ[X]
abbrev Duo := Pol × Pol

def wedge (u v : Duo) : Pol := u.1 * v.2 - u.2 * v.1

def twist (d : Pol) (u : Duo) : Duo :=
  (d * u.1, d * u.2 - derivative d * u.1)

def back (u : Duo) : Duo := (taylor (-1) u.1, taylor (-1) u.2)

def D (n r : ℕ) : Pol := (C (n - (r : ℚ)) + X)^2 * (C (n + (r : ℚ) + 1) - X)^2
def E (n r : ℕ) (u : Duo) := twist (D n r) u
def Z (u : Duo) := twist (X^5) (back u)

lemma wedge_twist (d : Pol) (u v : Duo) :
    wedge (twist d u) (twist d v) = d^2 * wedge u v := by
  unfold wedge twist
  dsimp
  ring

lemma wedge_Z (u v : Duo) :
    wedge (Z u) (Z v) = X^10 * taylor (-1) (wedge u v) := by
  rw [Z, Z, wedge_twist]
  simp only [wedge, back, map_sub, taylor_mul, ← pow_mul]

lemma degD (n r : ℕ) : (D n r).natDegree ≤ 4 := by
  unfold D
  compute_degree!

lemma D_at (n r : ℕ) (k : ℚ) :
    (D n r).eval k = (n - (r : ℚ) + k)^2 * (n + (r : ℚ) + 1 - k)^2 := by
  simp [D]

lemma D'_at (n r : ℕ) (k : ℚ) :
    (derivative (D n r)).eval k =
      2 * (n - (r : ℚ) + k) * (n + (r : ℚ) + 1 - k)^2 -
      2 * (n - (r : ℚ) + k)^2 * (n + (r : ℚ) + 1 - k) := by
  simp [D, derivative_pow]; ring

lemma D_ne {n r k : ℕ} (hr : r < n) (hk : k ≤ n) : (D n r).eval (k:ℚ) ≠ 0 := by
  rw [D_at]
  have h : (r : ℚ) < n := by exact_mod_cast hr
  have h' : (k : ℚ) ≤ n := by exact_mod_cast hk
  have h1 : (0 : ℚ) < n - (r : ℚ) + k := by linarith
  have h2 : (0 : ℚ) < n + (r : ℚ) + 1 - k := by linarith
  positivity

lemma poly_zero {p : Pol} {m : ℕ} (hd : p.natDegree < m)
    (h : ∀ i : ℕ, i < m → p.eval (i:ℚ) = 0) : p = 0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin m ↦ (i.val : ℚ))
    (fun _ _ e ↦ Fin.ext (Nat.cast_injective e)) (fun i ↦ h i i.isLt) (by simpa)

lemma exists_point {p : Pol} (hp : p ≠ 0) :
    ∃ i : ℕ, i ≤ p.natDegree ∧ p.eval (i:ℚ) ≠ 0 := by
  by_contra! h
  exact hp (poly_zero (Nat.lt_succ_self _) fun i hi ↦ h i (by omega))

/-! A rational function cannot have the prescribed logarithmic increment:
on a short integer orbit only the step at zero has a pole.  We use the
cross-products, so intermediate zero denominators need no exclusions. -/

def cross (u : Duo) (a b : ℚ) : Pol :=
  taylor a u.2 * taylor b u.1 - taylor b u.2 * taylor a u.1

lemma cross_step {n r : ℕ} {u : Duo} (h : wedge (E n r u) (Z u) = 0) (a : ℚ) :
    taylor a (D n r) * (X + C a) * cross u a (a-1) =
      (taylor a (derivative (D n r)) * (X + C a) - 5 * taylor a (D n r)) *
        taylor a u.1 * taylor (a-1) u.1 := by
  have hh := congrArg (taylor a) h
  simp only [wedge, E, Z, twist, back, derivative_X_pow, taylor_mul, taylor_pow,
    map_sub, taylor_taylor, taylor_X, taylor_C, map_zero, ← sub_eq_add_neg] at hh
  apply mul_left_cancel₀ (show (X + C a : Pol)^4 ≠ 0 from
    pow_ne_zero _ (by simpa using (X_sub_C_ne_zero (-a))))
  unfold cross
  norm_num [map_ofNat] at hh
  generalize X + C a = z at hh ⊢
  linear_combination -hh

def Regular (u : Duo) (a b : ℚ) : Prop :=
  ∃ d v : Pol, d.eval 0 ≠ 0 ∧ d * cross u a b = v * taylor a u.1 * taylor b u.1

lemma Regular.trans {u : Duo} {a b c : ℚ} (hu : u.1 ≠ 0)
    (hab : Regular u a b) (hbc : Regular u b c) : Regular u a c := by
  obtain ⟨d,v,hd,h⟩ := hab
  obtain ⟨e,w,he,g⟩ := hbc
  refine ⟨d*e, e*v+d*w, by simpa using mul_ne_zero hd he, ?_⟩
  apply mul_left_cancel₀ (show taylor b u.1 ≠ 0 by simpa [taylor_eq_zero])
  unfold cross at *
  linear_combination e * taylor c u.1 * h + d * taylor a u.1 * g

lemma regular_run {n r : ℕ} {u : Duo} (hu : u.1 ≠ 0)
    (h : wedge (E n r u) (Z u) = 0) (b : ℚ) (m : ℕ)
    (hv : ∀ i : ℕ, i < m → (D n r).eval (b+i+1) ≠ 0 ∧ b+i+1 ≠ 0) :
    Regular u (b+m) b := by
  induction m with
  | zero => exact ⟨1,0, by simp, by simp [cross]⟩
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    refine Regular.trans (b := b+m) hu ?_ (ih fun i hi ↦ hv i (by omega))
    obtain ⟨h₁,h₂⟩ := hv m (by omega)
    have hh := cross_step h (b+m+1)
    rw [add_sub_cancel_right] at hh
    exact ⟨_,_, by simp [taylor_eval, h₁, h₂], hh⟩

lemma wedge_ne {n r : ℕ} {u : Duo} (hu : u.1 ≠ 0) (hs : r + u.1.natDegree + 1 < n) :
    wedge (E n r u) (Z u) ≠ 0 := by
  intro h
  obtain ⟨a,ha,pa⟩ := exists_point hu
  obtain ⟨b,hb',pb⟩ : ∃ b : ℕ, b ≤ u.1.natDegree ∧ u.1.eval (-(b:ℚ)-1) ≠ 0 := by
    by_contra! hn
    exact hu (eq_zero_of_natDegree_lt_card_of_eval_eq_zero u.1
      (f := fun i : Fin (u.1.natDegree+1) ↦ -(i.val:ℚ)-1)
      (by intro i j e; simp at e; exact Fin.ext e)
      (fun i ↦ hn i.val (by omega)) (by simp))
  have h₁ := regular_run hu h 0 a (by
    intro i hi
    simp only [zero_add]
    exact ⟨by simpa using D_ne (n := n) (r := r) (k := i+1) (by omega) (by omega),
      by positivity⟩)
  have h₂ := regular_run hu h (-(b:ℚ)-1) b (by
    intro i hi
    have : (i : ℚ) < b := by exact_mod_cast hi
    have hbq : (r : ℚ) + b + 1 < n := by exact_mod_cast (show r+b+1 < n by omega)
    rw [D_at]
    have hpos : (0 : ℚ) < n - (r : ℚ) + (-(b:ℚ)-1+i+1) := by linarith
    have hpos' : (0 : ℚ) < n + (r : ℚ) + 1 - (-(b:ℚ)-1+i+1) := by linarith
    exact ⟨by positivity, by linarith⟩)
  rw [zero_add] at h₁
  rw [show -(b:ℚ)-1+b = -1 by ring] at h₂
  obtain ⟨d,v,hd,f⟩ := h₁
  obtain ⟨e,w,he,g⟩ := h₂
  have l := cross_step h 0
  rw [zero_sub, map_zero, add_zero] at l
  let c : ℚ := -(b:ℚ)-1
  have j : d*e*taylor 0 (D n r)*X * cross u a c =
      ((e*v+d*w)*taylor 0 (D n r)*X +
        d*e*(taylor 0 (derivative (D n r))*X-5*taylor 0 (D n r))) *
          taylor (a:ℚ) u.1 * taylor c u.1 := by
    apply mul_left_cancel₀ (show taylor 0 u.1 * taylor (-1) u.1 ≠ 0 by
      simp [taylor_eq_zero, hu])
    change d * cross u a 0 = _ at f
    change e * cross u (-1) c = w * taylor (-1) u.1 * taylor c u.1 at g
    unfold cross at *
    linear_combination
      e * taylor 0 (D n r) * X * taylor (-1) u.1 * taylor c u.1 * f +
      d * taylor 0 (D n r) * X * taylor 0 u.1 * taylor (a:ℚ) u.1 * g +
      d * e * taylor (a:ℚ) u.1 * taylor c u.1 * l
  have j' := congrArg (eval (0:ℚ)) j
  have hd0 : (D n r).eval (0:ℚ) ≠ 0 := by
    simpa using D_ne (n := n) (r := r) (k := 0) (by omega) (by omega)
  simp [taylor_eval, hd, he, pa, c, pb, hd0] at j'

/-! Rank by transport of minors.  The companion step can lose at most
`ord_k p` from the two-column minors.  At the first step every minor of
the translated rows contains `X^10`, not just `X^5`. -/

lemma ord_budget (p : Pol) (m : ℕ) :
    ∑ k ∈ range m, rootMultiplicity (k:ℚ) p ≤ p.natDegree := by
  let s := (range m).image (fun k : ℕ ↦ (k:ℚ))
  have h : ∑ k ∈ s, p.roots.count k ≤ p.roots.card := by
    rw [← Multiset.sum_count_eq_card (s := s ∪ p.roots.toFinset) (m := p.roots)
      (fun a ha ↦ mem_union_right _ (Multiset.mem_toFinset.mpr ha))]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)
  unfold s at h
  rw [sum_image (fun _ _ _ _ he ↦ Nat.cast_injective he)] at h
  simpa only [Polynomial.count_roots] using h.trans (card_roots' p)

lemma cancel_ord {p q : Pol} {x : ℚ} {m : ℕ} (hp : p ≠ 0)
    (h : (X-C x)^m ∣ p*q) :
    (X-C x)^(m - rootMultiplicity x p) ∣ q := by
  by_cases hq : q = 0
  · simp [hq]
  have h' := (le_rootMultiplicity_iff (mul_ne_zero hp hq)).2 h
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)] at h'
  exact (le_rootMultiplicity_iff hq).1 (by omega)

lemma step_minors {n r t : ℕ} {v : ℕ → Duo}
    (hv : ∀ i < t, E n r (v (i+1)) = Z (v i)) (i j : ℕ) (hi : i < t) (hj : j < t) :
    D n r ^ 2 * wedge (v (i+1)) (v (j+1)) =
      X^10 * taylor (-1) (wedge (v i) (v j)) := by
  rw [← wedge_twist, ← wedge_Z]
  change wedge (E n r _) (E n r _) = _
  rw [hv i hi, hv j hj]

lemma recover_head {t : ℕ} {v : ℕ → Duo} {p : ℕ → Pol}
    (h : ∑ i ∈ range (t+1), p i * (v i).1 = 0)
    (g : ∑ i ∈ range (t+1), p i * (v i).2 = 0)
    (hp : p 0 ≠ 0) {x : ℚ} {m : ℕ}
    (hw : ∀ i < t, ∀ j < t, (X-C x)^m ∣ wedge (v (i+1)) (v (j+1))) :
    ∀ i ≤ t, ∀ j ≤ t,
      (X-C x)^(m - rootMultiplicity x (p 0)) ∣ wedge (v i) (v j) := by
  have hh (j : ℕ) (hj : j < t) :
      (X-C x)^(m - rootMultiplicity x (p 0)) ∣ wedge (v 0) (v (j+1)) := by
    apply cancel_ord hp
    have he : ∑ i ∈ range (t+1), p i * wedge (v i) (v (j+1)) = 0 := by
      simp only [wedge, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, h, g,
        zero_mul, sub_zero]
    rw [sum_range_succ'] at he
    rw [eq_neg_of_add_eq_zero_right he, dvd_neg]
    exact dvd_sum (fun i hi ↦ dvd_mul_of_dvd_right (hw i (mem_range.mp hi) j hj) _)
  rintro (_|i) hi (_|j) hj
  · simp [wedge, mul_comm]
  · exact hh j (by omega)
  · rw [show wedge (v (i+1)) (v 0) = -wedge (v 0) (v (i+1)) by unfold wedge; ring,
      dvd_neg]
    exact hh i (by omega)
  · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le ..)) (hw i (by omega) j (by omega))

lemma transport {n r t : ℕ} {v : ℕ → Duo} {p : ℕ → Pol}
    (hr : r < n) (hv : ∀ i < t, E n r (v (i+1)) = Z (v i))
    (h : ∑ i ∈ range (t+1), p i * (v i).1 = 0)
    (g : ∑ i ∈ range (t+1), p i * (v i).2 = 0)
    (hp : p 0 ≠ 0) (k : ℕ) (hk : k ≤ n) :
    ∀ i ≤ t, ∀ j ≤ t,
      (X-C (k:ℚ))^(10 - ∑ a ∈ range (k+1), rootMultiplicity (a:ℚ) (p 0)) ∣
        wedge (v i) (v j) := by
  induction k with
  | zero =>
    rw [show 0+1 = (1:ℕ) by rfl, sum_range_one]
    apply recover_head h g hp
    intro i hi j hj
    have hd := pow_ne_zero 2 (D_ne hr hk)
    have he : ¬IsRoot (D n r ^ 2) ((0:ℕ):ℚ) := by simpa [IsRoot] using hd
    have hs := step_minors hv i j hi hj
    have l := cancel_ord (show D n r ^ 2 ≠ 0 from fun hh ↦ he (by simp [hh, IsRoot]))
      (x := ((0:ℕ):ℚ)) (m := 10) (q := wedge (v (i+1)) (v (j+1)))
      (by rw [hs]; simp)
    simpa only [rootMultiplicity_eq_zero he, Nat.sub_zero] using l
  | succ k ih =>
    rw [sum_range_succ, ← Nat.sub_sub]
    apply recover_head h g hp
    intro i hi j hj
    have he : ¬IsRoot (D n r ^ 2) ((k+1:ℕ):ℚ) := by
      rw [IsRoot.def, eval_pow]
      exact pow_ne_zero _ (D_ne hr hk)
    have hs := step_minors hv i j hi hj
    have l := ih (by omega) i (by omega) j (by omega)
    rw [X_sub_C_pow_dvd_iff, ← taylor_apply] at l
    have ll : (X-C ((k+1:ℕ):ℚ))^(10 - ∑ a ∈ range (k+1), rootMultiplicity (a:ℚ) (p 0)) ∣
        D n r ^ 2 * wedge (v (i+1)) (v (j+1)) := by
      rw [hs]
      apply dvd_mul_of_dvd_right
      rwa [X_sub_C_pow_dvd_iff, ← taylor_apply, taylor_taylor, Nat.cast_succ,
        add_neg_cancel_right]
    simpa only [rootMultiplicity_eq_zero he, Nat.sub_zero] using
      cancel_ord (show D n r ^ 2 ≠ 0 from fun hh ↦ he (by simp [hh, IsRoot])) ll

def Fits (v : Duo) (d : ℕ) : Prop := v.1.natDegree ≤ d ∧ v.2.natDegree ≤ d

lemma Fits.tw {v : Duo} {d b : ℕ} (hv : Fits v d) {p : Pol} (hp : p.natDegree ≤ b) :
    Fits (twist p v) (b+d) := by
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add hp hv.1),
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hp hv.2))
      (natDegree_mul_le.trans (Nat.add_le_add
        ((natDegree_derivative_le p).trans ((Nat.sub_le ..).trans hp)) hv.1)))⟩

lemma Fits.z {v : Duo} {d : ℕ} (hv : Fits v d) : Fits (Z v) (5+d) := by
  have hb : Fits (back v) d := by simpa [back, Fits, natDegree_taylor] using hv
  exact hb.tw (by simp)

lemma Fits.w {u v : Duo} {d b : ℕ} (hu : Fits u d) (hv : Fits v b) :
    (wedge u v).natDegree ≤ d+b :=
  (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hu.1 hv.2))
    (natDegree_mul_le.trans (Nat.add_le_add hu.2 hv.1)))

/-- No relation of order below ten between the successive translated pairs. -/
lemma independent_shifts {n r t d : ℕ} {v : ℕ → Duo} {p : ℕ → Pol}
    (hs : r+2*d+2 < n) (hv : ∀ i < t, E n r (v (i+1)) = Z (v i))
    (hf : ∀ i ≤ t, Fits (v i) d) (ha : ∀ i ≤ t, (v i).1 ≠ 0)
    (hp : ∀ i ≤ t, (p i).natDegree < 10)
    (h : ∑ i ∈ range (t+1), p i * (v i).1 = 0)
    (g : ∑ i ∈ range (t+1), p i * (v i).2 = 0) :
    ∀ i ≤ t, p i = 0 := by
  induction t generalizing p v with
  | zero =>
    simp only [Nat.zero_add, sum_range_one] at h
    simpa using (mul_eq_zero.mp h).resolve_right (ha 0 le_rfl)
  | succ t ih =>
    have h0 : p 0 = 0 := by
      by_contra hn
      have hw : wedge (v 0) (v 1) = 0 := by
        apply poly_zero (m := n) (((hf 0 (by omega)).w (hf 1 (by omega))).trans_lt
          (by omega))
        intro k hk
        have hc := transport (n := n) (r := r) (by omega) hv h g hn k hk.le 0
          (by omega) 1 (by omega)
        have he := ord_budget (p 0) (k+1)
        have hdeg := hp 0 (by omega)
        have hc' : X-C (k:ℚ) ∣ wedge (v 0) (v 1) :=
          dvd_trans (dvd_pow_self _ (by omega)) hc
        exact (dvd_iff_isRoot.mp hc')
      have hh := (hf 0 (by omega)).1
      apply wedge_ne (n := n) (r := r) (ha 0 (by omega)) (by omega)
      rw [← hv 0 (by omega), E, E, wedge_twist, hw, mul_zero]
    rw [sum_range_succ', h0, zero_mul, add_zero] at h g
    rintro (_|i) hi
    · exact h0
    exact ih (v := fun i ↦ v (i+1)) (p := fun i ↦ p (i+1))
      (fun j hj ↦ hv (j+1) (by omega)) (fun j hj ↦ hf _ (by omega))
      (fun j hj ↦ ha _ (by omega)) (fun j hj ↦ hp _ (by omega)) h g i (by omega)

def weight (n r k : ℕ) : ℚ :=
  ((n+k-r).factorial : ℚ)^2 / (((n+r-k).factorial : ℚ)^2 * (k.factorial : ℚ)^5)

def H (n r k : ℕ) : ℚ :=
  5 * harmonic k - 2 * harmonic (n+k-r) - 2 * harmonic (n+r-k)

def value (n r : ℕ) (v : Duo) (k : ℕ) : ℚ :=
  weight n r k * (H n r k * v.1.eval (k:ℚ) + v.2.eval (k:ℚ))

lemma weight_ne (n r k : ℕ) : weight n r k ≠ 0 := by
  unfold weight
  positivity

lemma weight_zero {n k : ℕ} (h : k ≤ n) : weight n 0 k = coefficient n k := by
  simp only [weight, coefficient, Nat.add_zero, Nat.sub_zero, Nat.cast_choose ℚ h,
    Nat.cast_choose ℚ (show k ≤ n+k by omega), Nat.add_sub_cancel]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma value_E {n r k : ℕ} (hr : r < n) (hk : k ≤ n) (v : Duo) :
    value n (r+1) (E n r v) k = value n r v k := by
  let a := n+k-(r+1)
  let b := n+r-k
  have ha : n+k-r = a+1 := by unfold a; omega
  have hb : n+(r+1)-k = b+1 := by unfold b; omega
  have ea : (n:ℚ) - r + k = (a:ℚ)+1 := by
    unfold a; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have eb : (n:ℚ) + r + 1 - k = (b:ℚ)+1 := by
    unfold b; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ew : weight n (r+1) k * (D n r).eval (k:ℚ) = weight n r k := by
    unfold weight
    rw [ha, hb, Nat.factorial_succ, Nat.factorial_succ, D_at, ea, eb]
    change ((a.factorial:ℚ)^2 / (_ * _) * _) = _
    push_cast
    field_simp
    rfl
  have eh : H n (r+1) k * (D n r).eval (k:ℚ) - (derivative (D n r)).eval (k:ℚ) =
      H n r k * (D n r).eval (k:ℚ) := by
    unfold H
    rw [ha, hb, D_at, D'_at, ea, eb, harmonic_succ, harmonic_succ]
    change (5 * harmonic k - 2 * harmonic a - 2 * _) * _ - _ =
      (5 * harmonic k - 2 * _ - 2 * harmonic b) * _
    push_cast
    field_simp
    ring
  unfold value
  simp only [E, twist, eval_mul, eval_sub]
  rw [← ew]
  linear_combination weight n (r+1) k * v.1.eval (k:ℚ) * eh

lemma value_Z_zero (n r : ℕ) (v : Duo) : value n (r+1) (Z v) 0 = 0 := by
  simp [value, Z, twist]

lemma value_Z (n r k : ℕ) (v : Duo) :
    value n (r+1) (Z v) (k+1) = value n r v k := by
  have ha : n+(k+1)-(r+1) = n+k-r := by omega
  have hb : n+(r+1)-(k+1) = n+r-k := by omega
  have hw : weight n (r+1) (k+1) * ((k:ℚ)+1)^5 = weight n r k := by
    unfold weight
    rw [ha, hb, Nat.factorial_succ]
    push_cast
    field_simp
  have hh : H n (r+1) (k+1) = H n r k + 5 / ((k:ℚ)+1) := by
    unfold H
    rw [ha,hb,harmonic_succ]
    push_cast; ring
  unfold value
  simp only [Z, twist, back, derivative_X_pow, eval_mul, eval_sub, eval_C, eval_pow, eval_X,
    taylor_eval, Nat.cast_succ, add_neg_cancel_right]
  rw [← hw, hh]
  norm_num
  field_simp
  ring

lemma value_wedge {n r k : ℕ} {u v : Duo}
    (hu : value n r u k = 0) (hv : value n r v k = 0) :
    (wedge u v).eval (k:ℚ) = 0 := by
  have h := (mul_eq_zero.mp hu).resolve_left (weight_ne n r k)
  have g := (mul_eq_zero.mp hv).resolve_left (weight_ne n r k)
  simp only [wedge, eval_sub, eval_mul]
  linear_combination u.1.eval (k:ℚ) * g - v.1.eval (k:ℚ) * h

/-- Zero estimate on consecutive Taylor coefficients. -/
lemma value_zero {n r d m : ℕ} {v : Duo} (hf : Fits v d)
    (hs : r+d+1 < n) (hm : 2*d+9 < m) (hn : m ≤ n)
    (hz : ∀ k < m, value n r v k = 0) : v = 0 := by
  have ha : v.1 = 0 := by
    by_contra h
    apply wedge_ne (n := n) (r := r) h (by have := hf.1; omega)
    apply poly_zero (m := m) (((hf.tw (degD n r)).w hf.z).trans_lt (by omega))
    intro k hk
    apply value_wedge (n := n) (r := r+1)
    · exact (value_E (n := n) (r := r) (k := k) (by omega) (by omega) v).trans (hz k hk)
    · cases k with
      | zero => exact value_Z_zero ..
      | succ k => rw [value_Z, hz k (by omega)]
  have hb : v.2 = 0 := by
    apply poly_zero (m := m) (hf.2.trans_lt (by omega))
    intro k hk
    simpa [value, ha, weight_ne] using hz k hk
  exact Prod.ext ha hb

abbrev Series := ℕ → ℚ
def slide (j : ℕ) (s : Series) : Series :=
  fun k ↦ if j ≤ k then s (k-j) else 0

@[simp] lemma slide_zero (s : Series) : slide 0 s = s := by
  ext; simp [slide]

def Model (n r : ℕ) (s : Series) (v : Duo) : Prop :=
  Fits v (5*r+4) ∧ ∀ k ≤ n, value n r v k = s k

lemma Model.raise {n r : ℕ} {s : Series} {v : Duo} (h : Model n r s v) (hr : r < n) :
    Model n (r+1) s (E n r v) := by
  have hd := h.1.tw (degD n r)
  exact ⟨⟨hd.1.trans (by omega), hd.2.trans (by omega)⟩,
    fun k hk ↦ (value_E hr hk _).trans (h.2 k hk)⟩

lemma Model.shift {n r j : ℕ} {s : Series} {v : Duo} (h : Model n r (slide j s) v) :
    Model n (r+1) (slide (j+1) s) (Z v) := by
  refine ⟨by convert h.1.z using 1; omega, ?_⟩
  rintro (_|k) hk
  · simp [value_Z_zero, slide]
  rw [value_Z, h.2 k (by omega)]
  simp [slide]

lemma Model.all {n r t : ℕ} {s : Series} {v : Duo} (h : Model n r s v)
    (ha : v.1 ≠ 0) (ht : r+t ≤ n) (i : ℕ) (hi : i ≤ t) :
    ∃ u, Model n (r+t) (slide i s) u ∧ u.1 ≠ 0 := by
  induction t generalizing i with
  | zero =>
    have : i = 0 := by omega
    exact ⟨v, by simpa [this] using h, ha⟩
  | succ t ih =>
    rw [← Nat.add_assoc]
    cases i with
    | zero =>
      obtain ⟨u,hu,hm⟩ := ih (by omega) 0 (by omega)
      exact ⟨_,hu.raise (by omega), mul_ne_zero
        (show D n (r+t) ≠ 0 from fun e ↦ D_ne (n := n) (r := r+t) (k := 0)
          (by omega) (by omega) (by simp [e])) hm⟩
    | succ i =>
      obtain ⟨u,hu,hm⟩ := ih (by omega) i (by omega)
      exact ⟨_,hu.shift, mul_ne_zero (pow_ne_zero _ X_ne_zero)
        (by simpa [back, taylor_eq_zero] using hm)⟩

lemma Model.unique {n r : ℕ} {s : Series} {v w : Duo}
    (h : Model n r s v) (g : Model n r s w) (hn : 12*r + 20 < n) : v = w := by
  apply sub_eq_zero.mp
  have hf : Fits (v-w) (5*r+4) := ⟨(natDegree_sub_le _ _).trans (max_le h.1.1 g.1.1),
      (natDegree_sub_le _ _).trans (max_le h.1.2 g.1.2)⟩
  apply value_zero (n := n) (r := r) (m := n) hf (by omega) (by omega) le_rfl
  intro k hk
  have he : value n r (v-w) k = value n r v k - value n r w k := by
    simp only [value, Prod.fst_sub, Prod.snd_sub, eval_sub]; ring
  rw [he, h.2 k hk.le, g.2 k hk.le, sub_self]

lemma Model.rank {n r t : ℕ} {s : Series} {v : Duo} (h : Model n r s v)
    (hn : 12*(r+t)+50 < n) (ha : v.1 ≠ 0)
    (p : ℕ → Pol) (hp : ∀ i ≤ t, (p i).natDegree < 10)
    (hz : ∀ k ≤ n, ∑ i ∈ range (t+1), (p i).eval (k:ℚ) * slide i s k = 0) :
    ∀ i ≤ t, p i = 0 := by
  choose! w hw hw' using h.all (t := t) ha (by omega)
  have ht : ∀ i < t, E n (r+t) (w (i+1)) = Z (w i) := fun i hi ↦
    ((hw (i+1) (by omega)).raise (by omega)).unique (hw i hi.le).shift (by omega)
  let u : Duo := (∑ i ∈ range (t+1), p i * (w i).1, ∑ i ∈ range (t+1), p i * (w i).2)
  have hu : Fits u (5*(r+t)+4+9) := by
    constructor
    · dsimp only [u]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have h₁ := hp i (by simp at hi; omega)
      have h₂ := (hw i (by simp at hi; omega)).1.1
      exact natDegree_mul_le.trans (by omega)
    · dsimp only [u]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have h₁ := hp i (by simp at hi; omega)
      have h₂ := (hw i (by simp at hi; omega)).1.2
      exact natDegree_mul_le.trans (by omega)
  have he : u = 0 := by
    apply value_zero (m := n) (n := n) (r := r+t) hu (by omega) (by omega) le_rfl
    intro k hk
    rw [← hz k hk.le]
    simp only [value, u, eval_finsetSum, eval_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← (hw i (by simp at hi; omega)).2 k hk.le, value]
    ring
  exact independent_shifts (n := n) (r := r+t) (d := 5*(r+t)+4) (by omega) ht
    (fun i hi ↦ (hw i hi).1) hw' hp (congrArg Prod.fst he) (congrArg Prod.snd he)

/-! The ten Taylor strings and the coefficient transform of a Padé row. -/
abbrev Idx := Bool × Fin 5
def G (n : ℕ) (i : Idx) : Series := fun k ↦
  (k:ℚ)^i.2.val * coefficient n k * (if i.1 then H n 0 k else 1)

def pol {d : ℕ} (a : Fin d → ℚ) : Pol := ∑ i, C (a i) * X^i.val

lemma pol_deg {d : ℕ} (a : Fin (d+1) → ℚ) : (pol a).natDegree ≤ d := by
  unfold pol
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simp; omega)

lemma pol_coeff {d : ℕ} (a : Fin d → ℚ) (i : Fin d) : (pol a).coeff i.val = a i := by
  simp [pol, finsetSum_coeff, Fin.val_inj]

def base (a : Idx → ℚ) : Duo :=
  (pol (fun i ↦ a (true,i)), pol (fun i ↦ a (false,i)))

lemma base_model (n : ℕ) (a : Idx → ℚ) :
    Model n 0 (fun k ↦ ∑ i, a i * G n i k) (base a) := by
  refine ⟨⟨pol_deg _,pol_deg _⟩, ?_⟩
  intro k hk
  simp only [value, base, pol, weight_zero hk, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Fintype.sum_prod_type, Fintype.sum_bool, G, Bool.false_eq_true, ↓reduceIte,
    mul_add, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

lemma base_inj {a : Idx → ℚ} (h : base a = 0) (i : Idx) : a i = 0 := by
  rcases i with ⟨b,i⟩
  cases b
  · simpa [base, pol_coeff] using congrArg (fun v : Duo ↦ v.2.coeff i.val) h
  · simpa [base, pol_coeff] using congrArg (fun v : Duo ↦ v.1.coeff i.val) h

def liftPair (n : ℕ) : ℕ → Duo → Duo
  | 0, v => v
  | r+1, v => E n r (liftPair n r v)

lemma lift_model {n : ℕ} {s : Series} {v : Duo} (h : Model n 0 s v) {r : ℕ} (hr : r ≤ n) :
    Model n r s (liftPair n r v) := by
  induction r with
  | zero => exact h
  | succ r ih => exact (ih (by omega)).raise (by omega)

lemma lift_factor {n r : ℕ} (hr : r ≤ n) :
    ∃ d : Pol, d.eval 0 ≠ 0 ∧ ∀ v, liftPair n r v = twist d v := by
  induction r with
  | zero => exact ⟨1,by simp, fun v ↦ by simp [liftPair,twist]⟩
  | succ r ih =>
    obtain ⟨d,hd,h⟩ := ih (by omega)
    have he : (D n r).eval (0:ℚ) ≠ 0 := by
      simpa using D_ne (n := n) (r := r) (k := 0) (by omega) (by omega)
    refine ⟨D n r*d, by simp [hd,he], fun v ↦ ?_⟩
    simp only [liftPair, h, E, twist, derivative_mul]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

lemma split_scalar {d a b : Pol} (hd : d.eval 0 ≠ 0) (ha : a.natDegree ≤ 4)
    (h : d*a + X^5 * taylor (-1) b = 0) : a = 0 ∧ b = 0 := by
  have hc : (X-C (0:ℚ))^5 ∣ d*a := by
    rw [eq_neg_of_add_eq_zero_left h]; simp
  have hv := cancel_ord (show d ≠ 0 from fun he ↦ hd (by simp [he])) hc
  rw [rootMultiplicity_eq_zero (show ¬IsRoot d 0 from hd), Nat.sub_zero, map_zero,
    sub_zero] at hv
  have ha' : a = 0 := by
    by_contra hn
    have he := natDegree_le_of_dvd hv hn
    rw [natDegree_X_pow] at he
    omega
  exact ⟨ha', by simpa [ha', taylor_eq_zero] using h⟩

lemma split_pair {n r : ℕ} {v w : Duo} (hr : r ≤ n) (hv : Fits v 4)
    (h : liftPair n r v + Z w = 0) : v = 0 ∧ w = 0 := by
  obtain ⟨d,hd,he⟩ := lift_factor hr
  rw [he] at h
  obtain ⟨ha,hb⟩ := split_scalar (a := v.1) (b := w.1) hd hv.1 (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  simp only [Prod.snd_add, Z, twist, back, ha, hb, map_zero, mul_zero, sub_zero,
    Prod.snd_zero] at h₂
  obtain ⟨hc,hf⟩ := split_scalar hd hv.2 h₂
  exact ⟨Prod.ext ha hc, Prod.ext hb hf⟩

def combineRow (n r : ℕ) (a : ℕ → Idx → ℚ) : Series := fun k ↦
  ∑ j ∈ range (r+1), ∑ i, a j i * slide j (G n i) k

lemma row_model {n r : ℕ} (hr : r ≤ n) (a : ℕ → Idx → ℚ) :
    ∃ v, Model n r (combineRow n r a) v ∧ (v = 0 → ∀ j ≤ r, ∀ i, a j i = 0) := by
  induction r generalizing a with
  | zero =>
    have he : combineRow n 0 a = fun k ↦ ∑ i, a 0 i * G n i k := by
      funext k; simp [combineRow]
    refine ⟨base (a 0), he.symm ▸ base_model n (a 0), ?_⟩
    intro h j hj
    simpa [show j = 0 by omega] using base_inj h
  | succ r ih =>
    obtain ⟨v,hv,hz⟩ := ih (by omega) (fun j ↦ a (j+1))
    have h₁ := lift_model (base_model n (a 0)) hr
    have h₂ := Model.shift (j := 0) (s := combineRow n r (fun j ↦ a (j+1)))
      (by rwa [slide_zero] : Model n r _ v)
    refine ⟨liftPair n (r+1) (base (a 0)) + Z v, ⟨?_,?_⟩,?_⟩
    · exact ⟨(natDegree_add_le _ _).trans (max_le h₁.1.1 h₂.1.1),
        (natDegree_add_le _ _).trans (max_le h₁.1.2 h₂.1.2)⟩
    · intro k hk
      have add (u w : Duo) : value n (r+1) (u+w) k =
          value n (r+1) u k + value n (r+1) w k := by
        simp only [value, Prod.fst_add, Prod.snd_add, eval_add]; ring
      rw [add,h₁.2 k hk,h₂.2 k hk]
      conv_rhs => unfold combineRow; rw [sum_range_succ',add_comm]
      cases k <;> simp [slide,combineRow]
    · intro h
      obtain ⟨h₃,h₄⟩ := split_pair hr (base_model n (a 0)).1 h
      rintro (_|j) hj
      · exact base_inj h₃
      · exact hz h₄ j (by omega)

/-- A Padé row with more than half of the maximal contact order must
have nonzero harmonic component. -/
lemma normal_row {n r m : ℕ} {a : ℕ → Idx → ℚ} (hn : r ≤ n) (hm : 5*r+4 < m)
    (h : ∀ k < m, combineRow n r a k = 0) (h' : m ≤ n)
    (ha : ∃ j ≤ r, ∃ i, a j i ≠ 0) :
    ∃ v, Model n r (combineRow n r a) v ∧ v.1 ≠ 0 := by
  obtain ⟨v,hv,hz⟩ := row_model hn a
  refine ⟨v,hv,fun he ↦ ?_⟩
  have he' : v.2 = 0 := by
    apply poly_zero (hv.1.2.trans_lt hm)
    intro k hk
    simpa [value,he,weight_ne] using (hv.2 k (by omega)).trans (h k hk)
  obtain ⟨j,hj,i,hi⟩ := ha
  exact hi (hz (Prod.ext he he') j hj i)

/-! After multiplying the coefficient at index k by k!, the column
indexed by j carries a binomial, not k!/j!. -/
def L (n : ℕ) := (2*n).lcmUpto

lemma L_pos (n : ℕ) : 0 < L n := Nat.lcmUpto_pos _

lemma L_harmonic {n : ℕ} (k : ℕ) (hk : k ≤ 2*n) :
    ∃ a : ℤ, (a:ℚ) = L n * harmonic k := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    have hd : k+1 ∣ L n := dvd_lcm (f := id) (b := k+1) (mem_Icc.mpr ⟨by omega,hk⟩)
    obtain ⟨b,hb⟩ := hd
    refine ⟨a+b,?_⟩
    rw [harmonic_succ,mul_add,← ha]
    push_cast
    rw [hb]
    push_cast
    field_simp

lemma scaled_G_int {n k : ℕ} (i : Idx) (hk : k ≤ n) :
    ∃ a : ℤ, (a:ℚ) = (L n:ℚ) * k.factorial * G n i k := by
  obtain ⟨a,ha⟩ := L_harmonic (n := n) k (by omega)
  obtain ⟨b,hb⟩ := L_harmonic (n := n) (n+k) (by omega)
  obtain ⟨c,hc⟩ := L_harmonic (n := n) (n-k) (by omega)
  refine ⟨(k:ℤ)^i.2.val * (n.choose k:ℤ)^2 * ((n+k).choose k:ℤ)^2 *
    (if i.1 then 5*a-2*b-2*c else L n), ?_⟩
  have hk' : (k.factorial:ℚ) ≠ 0 := by positivity
  unfold G coefficient H
  split <;> push_cast
  · rw [ha,hb,hc,Nat.sub_zero,Nat.add_zero]
    field_simp
  · field_simp

def entry (n k j : ℕ) (i : Idx) : ℚ :=
  (L n:ℚ) * k.factorial * slide j (G n i) k / j.factorial

lemma entry_eq {n k j : ℕ} (i : Idx) (hj : j ≤ k) :
    entry n k j i = (k.choose j : ℚ) * (L n * ((k-j).factorial : ℚ) * G n i (k-j)) := by
  rw [entry, slide, if_pos hj, Nat.cast_choose ℚ hj]
  field_simp

lemma entry_int {n k : ℕ} (hk : k ≤ n) (j : ℕ) (i : Idx) :
    ∃ a : ℤ, (a:ℚ) = entry n k j i := by
  by_cases hj : j ≤ k
  · obtain ⟨a,ha⟩ := scaled_G_int (n := n) (k := k-j) i (by omega)
    exact ⟨k.choose j * a,by rw [entry_eq i hj,← ha];push_cast;rfl⟩
  exact ⟨0, by simp [entry,slide,hj]⟩

open Real in
lemma L_le (n : ℕ) : (L n:ℝ) ≤ exp (14*n) := by
  have h := Chebyshev.psi_le_const_mul_self (x := ((2*n:ℕ):ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  apply (log_le_iff_le_exp (by exact_mod_cast L_pos n : (0:ℝ) < L n)).mp
  refine h.trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α := ℝ) n)]

open Real in
lemma choose_exp {k m : ℕ} (h : k ≤ m) (j : ℕ) : (k.choose j:ℝ) ≤ exp m := by
  calc
    _ ≤ (2:ℝ)^k := by exact_mod_cast Nat.choose_le_two_pow k j
    _ ≤ exp 1 ^ k := by gcongr; linarith [exp_one_gt_d9]
    _ ≤ exp m := by rw [← exp_nat_mul,mul_one,exp_le_exp]; exact_mod_cast h

lemma harm_size (k : ℕ) : |(harmonic k:ℝ)| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add]
    refine (abs_add_le _ _).trans ?_
    push_cast
    rw [abs_of_pos (by positivity : (0:ℝ) < ((k:ℝ)+1)⁻¹)]
    exact add_le_add ih (inv_le_one_of_one_le₀ (by simp))

open Real in
lemma G_bound {n k : ℕ} (hn : 20 ≤ n) (hk : k ≤ n) (i : Idx) :
    (k.factorial:ℝ) * |(G n i k:ℝ)| ≤ exp (12*n) := by
  have he : 1 ≤ exp (n:ℝ) := one_le_exp_iff.mpr (by positivity)
  have hj : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hH : |(H n 0 k:ℝ)| ≤ exp (2*n) := by
    simp only [H, Nat.sub_zero,Nat.add_zero]
    push_cast
    have h₁ := abs_le.mp (harm_size k)
    have h₂ := abs_le.mp (harm_size (n+k))
    have h₃ := abs_le.mp (harm_size (n-k))
    rw [Nat.cast_sub hk] at h₃
    push_cast at h₂
    have he' : 20 * (n:ℝ) ≤ exp (2*n) := by
      rw [two_mul,exp_add]
      have hn' : 20 ≤ (n:ℝ) := by exact_mod_cast hn
      nlinarith [add_one_le_exp n]
    rw [abs_le]; constructor <;> linarith
  have hf : |((if i.1 then H n 0 k else 1 : ℚ):ℝ)| ≤ exp (2*n) := by
    split
    · exact hH
    · simp [one_le_exp_iff]
  have ha := choose_exp (le_refl n) k
  have hb := choose_exp (show n+k ≤ 2*n by omega) k
  push_cast at hb
  have hp : (k:ℝ)^i.2.val ≤ exp n ^ 4 :=
    (pow_le_pow_left₀ (by positivity) (hj.trans (by linarith [add_one_le_exp n])) _).trans
      (pow_le_pow_right₀ he (by omega))
  calc
    _ = (k:ℝ)^i.2.val * (n.choose k:ℝ)^2 * ((n+k).choose k:ℝ)^2 *
        |((if i.1 then H n 0 k else 1 : ℚ):ℝ)| := by
      rw [G, Rat.cast_mul, Rat.cast_mul, abs_mul, abs_of_nonneg (by
        have : (0:ℝ) ≤ (coefficient n k:ℝ) := by exact_mod_cast coefficient_nonneg n k
        push_cast; positivity)]
      unfold coefficient
      push_cast
      field_simp
    _ ≤ exp n ^ 4 * exp n ^ 2 * exp (2*n) ^ 2 * exp (2*n) := by gcongr
    _ = _ := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add]
      congr 1; push_cast; ring

open Real in
lemma entry_bound {n k : ℕ} (hn : 20 ≤ n) (hk : k ≤ n) (j : ℕ) (i : Idx) :
    |(entry n k j i:ℝ)| ≤ exp (27*n) := by
  by_cases hj : j ≤ k
  · rw [entry_eq i hj]
    push_cast
    simp only [abs_mul,Nat.abs_cast,mul_assoc]
    calc
      _ ≤ exp n * (exp (14*n) * exp (12*n)) :=
        mul_le_mul (choose_exp hk j)
          (mul_le_mul (L_le n) (G_bound hn (by omega) i) (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [← exp_add,← exp_add]; congr 1;ring
  simp [entry, slide,hj, (exp_pos _).le]

section Siegel
attribute [local instance] Matrix.seminormedAddCommGroup

def normalized (a : ℕ → Idx → ℤ) (j : ℕ) (i : Idx) : ℚ := a j i / (j.factorial:ℚ)

open Real in
lemma small_kernel {α β : Type} [Fintype α] [Fintype β] {n : ℕ} (A : Matrix α β ℤ)
    (hp : 0 < Fintype.card α) (hlt : Fintype.card α < Fintype.card β)
    (hn : Fintype.card β ≤ n) (hm : 100001 * Fintype.card α ≤ 100000 * Fintype.card β)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ exp (27*n)) :
    ∃ a : β → ℤ, a ≠ 0 ∧ A.mulVec a = 0 ∧ ∀ j, |(a j:ℝ)| ≤ exp (2800000*n) := by
  obtain ⟨a,ha,h,hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hp
  refine ⟨a,ha,h, fun j ↦ ?_⟩
  have hn' : (Fintype.card β:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ Fintype.card β := by exact_mod_cast (hp.trans hlt)
  have hl : (Fintype.card α:ℝ) < Fintype.card β := by exact_mod_cast hlt
  have hm' : (100001:ℝ) * Fintype.card α ≤ 100000 * Fintype.card β := by exact_mod_cast hm
  have hc : ‖A‖ ≤ exp (27*n) := by
    rw [Matrix.norm_le_iff (by positivity)]
    simpa only [Int.norm_eq_abs] using hA
  have hh : max 1 ‖A‖ ≤ exp (27*n) :=
    max_le (one_le_exp_iff.mpr (by positivity)) hc
  rw [← Int.norm_eq_abs]
  refine ((norm_le_pi_norm a j).trans hb).trans ?_
  calc
    _ ≤ (Fintype.card β * max 1 ‖A‖ : ℝ) ^ (100000:ℝ) :=
      rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hp' (le_max_left ..))
        ((div_le_iff₀ (sub_pos.mpr hl)).2 (by linarith))
    _ ≤ (exp n * exp (27*n)) ^ (100000:ℝ) := by
      apply rpow_le_rpow (by positivity) _ (by norm_num)
      exact mul_le_mul (by linarith [add_one_le_exp n]) hh (by positivity) (by positivity)
    _ = _ := by rw [← exp_add, ← exp_mul]; congr 1; ring

open Real in
lemma pade {n r m : ℕ} (hn : 20 ≤ n) (hr : 10*(r+1) ≤ n)
    (hm : 5*r+4 < m) (hm' : 100001*m ≤ 100000*(10*(r+1))) :
    ∃ (a : ℕ → Idx → ℤ) (v : Duo),
      (∀ j i, |(a j i:ℝ)| ≤ exp (2800000*n)) ∧
      (∀ k < m, combineRow n r (normalized a) k = 0) ∧
      Model n r (combineRow n r (normalized a)) v ∧ v.1 ≠ 0 := by
  have ht : m < 10*(r+1) := by omega
  let B := Fin (r+1) × Idx
  have hc : Fintype.card B = 10*(r+1) := by simp [B,Idx]; ring
  have he (k : Fin m) (b : B) : ∃ z : ℤ, (z:ℚ) = entry n k b.1 b.2 :=
    entry_int (by omega) _ _
  choose A hA using he
  have hb (k : Fin m) (b : B) : |(A k b:ℝ)| ≤ exp (27*n) := by
    have e := entry_bound hn (show k.val ≤ n by omega) b.1 b.2
    rw [← hA] at e
    simpa using e
  obtain ⟨u,hu,hv,hw⟩ := small_kernel (n := n) (α := Fin m) (β := B) (Matrix.of A)
    (by simp; omega) (by rw [Fintype.card_fin,hc];omega) (by rwa [hc])
    (by rwa [Fintype.card_fin,hc]) hb
  let a (j : ℕ) (i : Idx) := if h : j < r+1 then u (⟨j,h⟩,i) else 0
  have h0 (k : ℕ) (hk : k < m) : combineRow n r (normalized a) k = 0 := by
    let l : Fin m := ⟨k,hk⟩
    have hh := congrArg (fun f : Fin m → ℤ ↦ (f l : ℚ)) hv
    change ((∑ b : B, A l b * u b : ℤ) : ℚ) = 0 at hh
    push_cast at hh
    apply mul_left_cancel₀ (show (L n:ℚ) * k.factorial ≠ 0 by have := L_pos n; positivity)
    rw [mul_zero,← hh,Fintype.sum_prod_type,combineRow,← Fin.sum_univ_eq_sum_range _ (r+1),
      mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hA]
    simp only [normalized,a,dif_pos j.isLt,Fin.eta,entry,l]
    ring
  have h₁ : ∃ j ≤ r, ∃ i, normalized a j i ≠ 0 := by
    by_contra! h
    apply hu
    funext b
    rcases b with ⟨j,i⟩
    have he' := h j.val (by omega) i
    have hj : (j.val.factorial:ℚ) ≠ 0 := by positivity
    simpa [normalized,a,show j.val ≤ r by omega,hj] using he'
  obtain ⟨v,hv',hvn⟩ := normal_row (by omega) hm h0 (by omega) h₁
  refine ⟨a,v,?_,h0,hv',hvn⟩
  intro j i
  unfold a
  split
  · exact hw _
  · simp [(exp_pos _).le]

end Siegel

def moments (s : Series) (j i : ℕ) : Series :=
  fun k ↦ (k:ℚ)^i * slide j s k

/-- Linear independence with no specialization at `z = 1`. Includes
all translates `0,...,t` and all Euler derivatives `0,...,9`. -/
lemma independent_moments {n r t : ℕ} {s : Series} {v : Duo}
    (h : Model n r s v) (hn : 12*(r+t)+50 < n) (ha : v.1 ≠ 0) :
    LinearIndependent ℚ (fun b : Fin (t+1) × Fin 10 ↦ moments s b.1 b.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  let a (j : ℕ) (i : Fin 10) := if h : j < t+1 then c (⟨j,h⟩,i) else 0
  have he : ∀ j ≤ t, pol (a j) = 0 := by
    refine h.rank hn ha (fun j ↦ pol (a j)) (fun j _ ↦ Nat.lt_succ_of_le (pol_deg _)) ?_
    intro k _
    rw [← Fin.sum_univ_eq_sum_range _ (t+1)]
    have hh := congrFun hc k
    simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      moments, Pi.zero_apply] at hh
    rw [← hh]
    apply sum_congr rfl
    intro j _
    simp only [pol, eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sum_mul,a,
      dif_pos j.isLt,Fin.eta,mul_assoc]
  obtain ⟨j,i⟩ := b
  have hp := congrArg (fun p : Pol ↦ p.coeff i.val) (he j (by omega))
  simpa [pol_coeff,a,show j.val ≤ t by omega] using hp

open Real in
theorem pade_rank {n r m t : ℕ} (hn : 12*(r+t)+50 < n)
    (hm : 5*r+4 < m) (hm' : 100001*m ≤ 100000*(10*(r+1))) :
    ∃ a : ℕ → Idx → ℤ,
      (∀ j i, |(a j i:ℝ)| ≤ exp (2800000*n)) ∧
      (∀ k < m, combineRow n r (normalized a) k = 0) ∧
      LinearIndependent ℚ (fun b : Fin (t+1) × Fin 10 ↦
        moments (combineRow n r (normalized a)) b.1 b.2) := by
  obtain ⟨a,v,h₁,h₂,h₃,h₄⟩ := pade (n := n) (by omega) (by omega) hm hm'
  exact ⟨a,h₁,h₂,independent_moments h₃ hn h₄⟩

/-! Euler differentiation on the dual of the space of polynomial rows.
The last column uses `(n(n+1)-x-x²)²` and its negative derivative. -/
def step {R : Type} [CommRing R] (n : ℕ) (u v : Idx → R) (i : Idx) : R :=
  if h : i.2.val < 4 then u (i.1,⟨i.2.val+1,by omega⟩) else
    let a := (n:R)*(n+1)
    a^2 * v (i.1,0) - 2*a * v (i.1,1) + (1-2*a) * v (i.1,2) +
    2 * v (i.1,3) + v (i.1,4) +
      if i.1 then 5 * u (false,4) + 2*a * v (false,0) + (4*a-2) * v (false,1) -
        6 * v (false,2) - 4 * v (false,3) else 0

abbrev Table := ℕ → Idx → ℚ
def T (n : ℕ) : Table →ₗ[ℚ] Table where
  toFun U j i := j * U j i + step n (U j) (U (j+1)) i
  map_add' := by
    intro U V
    funext j i
    simp only [Pi.add_apply, step]
    split <;> first | ring1 | split <;> ring
  map_smul' := by
    intro c U
    funext j i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,step]
    split <;> first | ring1 | split <;> ring

lemma T_apply (n : ℕ) (U : Table) (j : ℕ) (i : Idx) :
    T n U j i = j * U j i + step n (U j) (U (j+1)) i := rfl

def cf (n k : ℕ) : Table := fun j i ↦ slide j (G n i) k

lemma G_out {n k : ℕ} (hk : n < k) (i : Idx) : G n i k = 0 := by
  simp [G, coefficient, Nat.choose_eq_zero_of_lt hk]

lemma G_pair (n k : ℕ) :
    let d := ((n:ℚ)*(n+1)-k-(k:ℚ)^2)^2
    let e := 2*((n:ℚ)*(n+1)-k-(k:ℚ)^2)*(1+2*k)
    ((k:ℚ)+1)^5 * coefficient n (k+1) = d * coefficient n k ∧
    ((k:ℚ)+1)^5 * coefficient n (k+1) * H n 0 (k+1) =
      5 * ((k:ℚ)+1)^4 * coefficient n (k+1) + d * coefficient n k * H n 0 k +
        e * coefficient n k := by
  dsimp only
  rcases lt_trichotomy k n with hk|hk|hk
  · have h₁ := value_Z n 0 k ((0,1) : Duo)
    have h₂ := value_Z n 0 k ((1,0) : Duo)
    have h₃ := value_E (n := n) (r := 0) (k := k+1) (by omega) (by omega) ((0,1):Duo)
    have h₄ := value_E (n := n) (r := 0) (k := k+1) (by omega) (by omega) ((1,0):Duo)
    simp only [value, Z, E, twist, back, taylor_one, map_zero, map_one,
      eval_zero, eval_one, derivative_X_pow, eval_pow, eval_X,
      mul_zero,mul_one,add_zero,zero_add,sub_zero,zero_sub,
      weight_zero hk.le, weight_zero hk] at h₁ h₂ h₃ h₄
    have hd : (D n 0).eval ((k+1:ℕ):ℚ) = ((n:ℚ)*(n+1)-k-(k:ℚ)^2)^2 := by
      rw [D_at]; push_cast; ring
    have he : (derivative (D n 0)).eval ((k+1:ℕ):ℚ) =
        -(2*((n:ℚ)*(n+1)-k-(k:ℚ)^2)*(1+2*k)) := by
      rw [D'_at]; push_cast; ring
    rw [hd] at h₃ h₄
    rw [eval_neg,he] at h₄
    norm_num at h₁ h₂ h₃ h₄
    constructor
    · rw [← h₁,← h₃];ring
    · rw [← h₃,← h₁]
      rw [← h₃] at h₄
      rw [← h₁] at h₂
      linear_combination ((n:ℚ)*(n+1)-k-(k:ℚ)^2)^2 * h₂ - ((k:ℚ)+1)^5 * h₄
  · subst k
    simp [coefficient,show (n:ℚ)*(n+1)-n-(n:ℚ)^2 = 0 by ring]
  · simp [coefficient,Nat.choose_eq_zero_of_lt hk,Nat.choose_eq_zero_of_lt
      (show n < k+1 by omega)]

lemma G_step (n k : ℕ) (i : Idx) :
    step n (fun l ↦ G n l (k+1)) (fun l ↦ G n l k) i =
      ((k:ℚ)+1) * G n i (k+1) := by
  obtain ⟨b,l⟩ := i
  unfold step
  dsimp only
  split
  · simp only [G, Nat.cast_succ,pow_succ]
    ring
  · rename_i h
    have hl : l = 4 := by apply Fin.ext; change l.val = 4; omega
    subst l
    obtain ⟨hq,hp⟩ := G_pair n k
    cases b
    · norm_num [G]
      linear_combination -hq
    · norm_num [G]
      linear_combination -hp

lemma T_cf (n k : ℕ) : T n (cf n k) = (k:ℚ) • cf n k := by
  funext j i
  rw [T_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  rcases lt_trichotomy j k with h|h|h
  · obtain ⟨m,hm⟩ : ∃ m, k = j+m+1 := ⟨k-j-1,by omega⟩
    subst k
    have hu : cf n (j+m+1) j = fun i ↦ G n i (m+1) := by
      ext i; simp [cf,slide,show j ≤ j+m+1 by omega,show j+m+1-j=m+1 by omega]
    have hv : cf n (j+m+1) (j+1) = fun i ↦ G n i m := by
      ext i; simp [cf,slide]
    rw [hu,hv,G_step]; push_cast; ring
  · subst j
    suffices step n (cf n k k) (cf n k (k+1)) i = 0 by rw [this,add_zero]
    unfold step
    split
    · simp [cf, slide, G]
    · simp [cf, slide, G]
  · have hj : ¬j ≤ k := by omega
    have hj' : ¬j+1 ≤ k := by omega
    simp [cf,slide,hj,hj',step]

def sh (b : ℕ) : Table →ₗ[ℚ] Table where
  toFun U j := U (b+j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff : Table →ₗ[ℚ] Table := sh 1 - LinearMap.id

def it (A : Table →ₗ[ℚ] Table) : ℕ → Table →ₗ[ℚ] Table
  | 0 => LinearMap.id
  | j+1 => A.comp (it A j)

@[simp] lemma it_zero (A : Table →ₗ[ℚ] Table) (U : Table) : it A 0 U = U := rfl
lemma it_succ (A : Table →ₗ[ℚ] Table) (l : ℕ) (U : Table) :
    it A (l+1) U = A (it A l U) := rfl
lemma it_comm (A : Table →ₗ[ℚ] Table) (l : ℕ) (U : Table) :
    it A l (A U) = A (it A l U) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [it_succ,ih,it_succ]

lemma sh_T (b n : ℕ) (U : Table) :
    sh b (T n U) = T n (sh b U) + (b:ℚ) • sh b U := by
  funext j i
  change T n U (b+j) i = T n (sh b U) j i + (b:ℚ) * U (b+j) i
  simp only [T_apply,show ∀ V : Table, ∀ j, sh b V j = V (b+j) from fun _ _ ↦ rfl,
    Nat.cast_add, add_assoc]
  ring

lemma diff_T (n : ℕ) (U : Table) : diff (T n U) = T n (diff U) + sh 1 U := by
  simp [diff,sh_T]; abel

lemma diff_sh (U : Table) : diff (sh 1 U) = sh 1 (diff U) := by simp [diff]

lemma diff_pow_T (n l : ℕ) (U : Table) :
    it diff (l+1) (T n U) = T n (it diff (l+1) U) + ((l:ℚ)+1) • sh 1 (it diff l U) := by
  induction l with
  | zero => simp [it_succ,diff_T]
  | succ l ih =>
    rw [it_succ,ih,map_add,map_smul,diff_T,diff_sh,Nat.cast_succ,add_smul,one_smul,
      it_succ diff (l+1) U, it_succ diff l U]
    simp only [add_smul,one_smul]
    abel

lemma const_diff (n l : ℕ) (x : Idx → ℚ) :
    it diff l (it (T n) l (fun _ ↦ x)) = (l.factorial:ℚ) • (fun _ : ℕ ↦ x) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [it_succ (T n),diff_pow_T,it_succ diff l,ih,map_smul]
    have h : sh 1 (fun _ ↦ x) = fun _ ↦ x := rfl
    have hz : diff (fun _ ↦ x) = 0 := sub_self (fun _ : ℕ ↦ x)
    rw [hz, smul_zero, map_zero, zero_add,map_smul,h,smul_smul,Nat.factorial_succ]
    push_cast; rfl

lemma const_diff_high (n l j : ℕ) (x : Idx → ℚ) (hj : j < l) :
    it diff l (it (T n) j (fun _ ↦ x)) = 0 := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [it_succ]
    by_cases he : j = l
    · subst j
      rw [const_diff,map_smul, show diff (fun _ ↦ x) = 0 from sub_self (fun _ : ℕ ↦ x),
        smul_zero]
    rw [ih (by omega),map_zero]

lemma diff_loc {U : Table} {l m : ℕ} (h : ∀ j, m ≤ j → j ≤ m+l → U j = 0) :
    it diff l U m = 0 := by
  induction l generalizing m with
  | zero => exact h m le_rfl (by omega)
  | succ l ih =>
    rw [it_succ]
    change it diff l U (1+m) - it diff l U m = 0
    rw [ih (m := 1+m) (by intros; apply h <;> omega),
      ih (m := m) (by intros; apply h <;> omega),sub_zero]

lemma T_loc (n l : ℕ) (U V : Table) (j : ℕ) (h : ∀ a ≤ j+l, U a = V a) :
    it (T n) l U j = it (T n) l V j := by
  induction l generalizing j with
  | zero => exact h j (by omega)
  | succ l ih =>
    funext i
    rw [it_succ,it_succ,T_apply,T_apply,ih j (by intros; apply h; omega),
      ih (j+1) (by intros; apply h; omega)]

lemma T_pow_cf (n l k : ℕ) : it (T n) l (cf n k) = (k:ℚ)^l • cf n k := by
  induction l with
  | zero => simp
  | succ l ih => rw [it_succ,ih,map_smul,T_cf,smul_smul,pow_succ]

def cut (l : ℕ) (U : Table) (b : Fin l × Idx) : ℚ := U b.1 b.2

def pad (l : ℕ) : ((Fin l × Idx) → ℚ) →ₗ[ℚ] Table where
  toFun x j i := if h : j < l then x (⟨j,h⟩,i) else 0
  map_add' := by intros; funext j i; simp; split <;> simp
  map_smul' := by intros; funext j i; simp

def pairing (r : ℕ) (p : ℕ → Idx → ℚ) : Table →ₗ[ℚ] ℚ where
  toFun U := ∑ j ∈ range (r+1), ∑ i, p j i * U j i
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c U
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl; intros; apply sum_congr rfl; intros; ring

lemma pairing_cf (n r b k : ℕ) (p : ℕ → Idx → ℚ) :
    pairing r p (sh b (cf n k)) = slide b (combineRow n r p) k := by
  change ∑ j ∈ range (r+1), ∑ i, p j i * slide (b+j) (G n i) k = _
  by_cases hb : b ≤ k
  · simp [slide,combineRow,hb, Nat.sub_sub, show ∀ j, b+j ≤ k ↔ j ≤ k-b by
      intro; omega]
  simp [slide,hb,show ∀ j, ¬b+j ≤ k by intro; omega]

abbrev Slots (t : ℕ) := Fin (t+1) × Fin 10

def jets (n r t : ℕ) (p : ℕ → Idx → ℚ) :
    Matrix (Slots t) (Fin (r+t+10) × Idx) ℚ :=
  LinearMap.toMatrix' (LinearMap.pi fun b : Slots t ↦
    (pairing r p).comp ((sh b.1).comp ((it (T n) b.2).comp (pad (r+t+10)))))

lemma jets_at (n r t : ℕ) (p : ℕ → Idx → ℚ) (b : Slots t) (U : Table) :
    (jets n r t p).mulVec (cut (r+t+10) U) b =
      pairing r p (sh b.1 (it (T n) b.2 U)) := by
  rw [jets,LinearMap.toMatrix'_mulVec]
  change (∑ j ∈ range (r+1), ∑ i, p j i *
    it (T n) b.2 (pad (r+t+10) (cut (r+t+10) U)) (b.1.val+j) i) =
      ∑ j ∈ range (r+1), ∑ i, p j i * it (T n) b.2 U (b.1.val+j) i
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have he := T_loc n b.2 (pad (r+t+10) (cut (r+t+10) U)) U (b.1.val+j)
    (by intro a ha; funext i; simp [pad,cut,show a < r+t+10 by omega])
  rw [he]

lemma jets_cf (n r t k : ℕ) (p : ℕ → Idx → ℚ) (b : Slots t) :
    (jets n r t p).mulVec (cut (r+t+10) (cf n k)) b =
      moments (combineRow n r p) b.1 b.2 k := by
  rw [jets_at,T_pow_cf,map_smul,map_smul,pairing_cf]; rfl

lemma jet_rank {n r t : ℕ} {p : ℕ → Idx → ℚ}
    (h : LinearIndependent ℚ (fun b : Slots t ↦ moments (combineRow n r p) b.1 b.2)) :
    (jets n r t p).rank = Fintype.card (Slots t) := by
  rw [← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  apply h c
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,← jets_cf n r t k p]
  simp only [Matrix.mulVec,dotProduct,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have hh := congrFun hc j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col,
    Matrix.transpose_apply] at hh
  rw [← sum_mul,hh,zero_mul]

lemma shifted_zero {n : ℕ} (P : Table →ₗ[ℚ] ℚ) (x : Idx → ℚ) (l b : ℕ)
    (h : ∀ i ≤ l, P (it (T n) i (fun _ ↦ x)) = 0) :
    P (sh b (it (T n) l (fun _ ↦ x))) = 0 := by
  induction l generalizing P with
  | zero => exact h 0 le_rfl
  | succ l ih =>
    rw [it_succ,sh_T,map_add,map_smul,ih P (fun j hj ↦ h j (by omega)),smul_zero,add_zero]
    exact ih (P.comp (T n)) (fun j hj ↦ h (j+1) (by omega))

def kernelColumn (n m K : ℕ) (x : Idx → ℚ) : Fin m ⊕ Fin K → Table
  | .inl k => cf n k
  | .inr j => it (T n) j (fun _ ↦ x)

lemma independent_columns {n m K l : ℕ} {x : Idx → ℚ} (hx : x ≠ 0) (hl : m+K ≤ l) :
    LinearIndependent ℚ (fun i ↦ cut l (kernelColumn n m K x i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let a (k : Fin m) := c (.inl k)
  let b (j : Fin K) := c (.inr j)
  let U := ∑ k : Fin m, a k • cf n k
  let V := ∑ j : Fin K, b j • it (T n) j (fun _ ↦ x)
  have eq (j : ℕ) (hj : j < l) : U j + V j = 0 := by
    funext i
    have he := congrFun hc (⟨j,hj⟩,i)
    simpa only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      Pi.add_apply, U,V,a,b,cut,kernelColumn] using he
  have hV (j : ℕ) (hj : m ≤ j) (hj' : j < l) : V j = 0 := by
    have he : U j = 0 := by
      funext i
      simp only [U,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
      apply sum_eq_zero
      intro k _
      simp [cf,slide,show ¬k.val ≥ j by omega]
    simpa [he] using eq j hj'
  have hb (i : Fin K) : b i = 0 := by
    by_contra hi
    obtain ⟨q,hq,hm⟩ := exists_max_image (univ.filter (fun j ↦ b j ≠ 0)) Fin.val
      ⟨i,by simp [hi]⟩
    have hq' := (mem_filter.mp hq).2
    have hh := diff_loc (U := V) (m := m) (l := q.val) (fun j h₁ h₂ ↦ hV j h₁ (by omega))
    unfold V at hh
    rw [map_sum,sum_eq_single_of_mem q (mem_univ q)] at hh
    · rw [map_smul,const_diff,Pi.smul_apply,Pi.smul_apply] at hh
      exact (smul_ne_zero hq' (smul_ne_zero (by positivity : (q.val.factorial:ℚ) ≠ 0) hx)) hh
    · intro j _ hj
      by_cases he : b j = 0
      · rw [he,zero_smul,map_zero]
      have hle := hm j (by simp [he])
      have hne : j.val ≠ q.val := fun e ↦ hj (Fin.ext e)
      rw [map_smul,const_diff_high n q j x (by omega),smul_zero]
  have ha (i : Fin m) : a i = 0 := by
    by_contra hi
    obtain ⟨q,hq,hm⟩ := exists_max_image (univ.filter (fun j ↦ a j ≠ 0)) Fin.val
      ⟨i,by simp [hi]⟩
    have hq' := (mem_filter.mp hq).2
    have hh : U q.val (false,0) = 0 := by
      have he := eq q (by omega)
      simp [V,hb] at he
      rw [he];rfl
    simp only [U,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [sum_eq_single_of_mem q (mem_univ q)] at hh
    · simp [cf,slide,G,coefficient,hq'] at hh
    · intro j _ hj
      by_cases he : a j = 0
      · simp [he]
      have hle := hm j (by simp [he])
      have hne : j.val ≠ q.val := fun e ↦ hj (Fin.ext e)
      simp [cf,slide,show ¬q.val ≤ j.val by omega]
  rintro (i|i)
  · exact ha i
  · exact hb i

lemma it_add (A : Table →ₗ[ℚ] Table) (i j : ℕ) (U : Table) :
    it A i (it A j U) = it A (i+j) U := by
  induction i with
  | zero => simp
  | succ i ih => rw [it_succ,ih,Nat.succ_add,it_succ]

/-- Specializing the differentiated polynomial rows at one costs at most
the defect in the Padé contact order plus a constant. -/
lemma specialize {n r m t K : ℕ} {p : ℕ → Idx → ℚ}
    (hm : ∀ k < m, combineRow n r p k = 0)
    (hs : LinearIndependent ℚ (fun b : Slots t ↦ moments (combineRow n r p) b.1 b.2))
    (ht : m+K ≤ r+t+10) (hk : 10*r+90 < m+K)
    (x : Idx → ℚ) (hx : ∀ i < K+10, pairing r p (it (T n) i (fun _ ↦ x)) = 0) :
    x = 0 := by
  by_contra h
  let B : Matrix (Fin (r+t+10) × Idx) (Fin m ⊕ Fin K) ℚ :=
    Matrix.of fun j i ↦ cut (r+t+10) (kernelColumn n m K x i) j
  have hb : B.rank = Fintype.card (Fin m ⊕ Fin K) := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card (independent_columns h ht)
  have he : jets n r t p * B = 0 := by
    ext b i
    change (jets n r t p).mulVec (cut _ (kernelColumn n m K x i)) b = 0
    cases i with
    | inl k =>
      rw [kernelColumn,jets_cf,moments,slide]
      split
      · rw [hm _ (by omega),mul_zero]
      · simp
    | inr j =>
      rw [kernelColumn,jets_at,it_add]
      exact shifted_zero _ _ _ _ (fun i hi ↦ hx i (by omega))
  have hd := Matrix.rank_add_rank_le_card_of_mul_eq_zero he
  rw [hb, jet_rank hs] at hd
  simp [Idx,Slots] at hd
  omega

/-! Eliminate the P column using the hypothesized small denominator.
Only eight large columns remain after the Cramer substitution. -/
abbrev pIdx : Idx := (true,0)
abbrev qIdx : Idx := (false,0)
abbrev Nine := {i : Idx // i ≠ pIdx}
def qNine : Nine := ⟨qIdx,by decide⟩

def insertPQ (a b : ℚ) : (Nine → ℚ) →ₗ[ℚ] (Idx → ℚ) where
  toFun x i := if h : i = pIdx then b*x qNine else
    if i = qIdx then a*x qNine else x ⟨i,h⟩
  map_add' := by intros; funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' := by
    intros; funext i; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

lemma insert_inj {a : ℚ} (ha : a ≠ 0) (b : ℚ) (x : Nine → ℚ)
    (hx : insertPQ a b x = 0) : x = 0 := by
  funext i
  have he := congrFun hx i.val
  simp only [insertPQ,LinearMap.coe_mk,AddHom.coe_mk,dif_neg i.property,
    Pi.zero_apply,Subtype.coe_eta] at he
  by_cases h : i.val = qIdx
  · rw [if_pos h] at he
    rw [show i = qNine from Subtype.ext h]; exact (mul_eq_zero.mp he).resolve_left ha
  rwa [if_neg h] at he

lemma insert_small (a b : ℚ) (i : Nine) (hi : i ≠ qNine) (j : Idx) :
    insertPQ a b (Pi.single i 1) j = if i.val = j then 1 else 0 := by
  have hq : (Pi.single i 1 : Nine → ℚ) qNine = 0 := Pi.single_eq_of_ne hi.symm _
  change (if h : j = pIdx then _ else _) = _
  split
  · subst j; simp [hq,i.property]
  · rename_i h
    split
    · subst j
      have he : i.val ≠ qIdx := fun e ↦ hi (Subtype.ext e)
      simp [hq,he]
    · simp [Pi.single_apply,Subtype.ext_iff,eq_comm]

lemma full_minor {J I : Type} [Fintype J] [Fintype I] [DecidableEq I]
    (A : Matrix J I ℚ) (ha : ∀ x, A.mulVec x = 0 → x = 0) :
    ∃ f : I → J, (A.submatrix f id).det ≠ 0 := by
  have hi : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact ha
  have hr : A.rank = Fintype.card I :=
    (LinearMap.finrank_range_of_inj hi).trans (Module.finrank_fintype_fun_eq_card ℚ)
  obtain ⟨κ,g,hg,hs,hl⟩ := exists_linearIndependent' ℚ A.transpose.col
  let _ : Finite κ := Finite.of_injective _ hg
  let _ := Fintype.ofFinite κ
  have hc : Fintype.card I = Fintype.card κ := by
    rw [← hr,← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols,← hs]
    exact finrank_span_eq_card hl
  let e := Fintype.equivOfCardEq hc
  refine ⟨g ∘ e,?_⟩
  rw [← Matrix.det_transpose]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  exact hl.comp e e.injective

def IntegralQ (x : ℚ) := ∃ z : ℤ, x = z

lemma det_lower {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (hi : ∀ i j, IntegralQ (A i j)) (hd : A.det ≠ 0) : 1 ≤ |(A.det:ℝ)| := by
  unfold IntegralQ at hi
  choose B hB using hi
  have he : A = (Int.castRingHom ℚ).mapMatrix (Matrix.of B) := by
    ext i j; exact hB i j
  rw [he,← RingHom.map_det] at hd ⊢
  simpa using (show (1:ℝ) ≤ |((Matrix.of B).det:ℝ)| by
    exact_mod_cast (Int.one_le_abs (by simpa using hd : (Matrix.of B).det ≠ 0)))

lemma cramer_bound {J : Type} [Fintype J] {M E₀ : ℝ}
    (A : Matrix J Nine ℚ) (hi : ∀ i j, IntegralQ (A i j))
    (hr : ∀ y, A.mulVec y = 0 → y = 0)
    (hb : ∀ i j, j ≠ qNine → |(A i j:ℝ)| ≤ M)
    (x : Nine → ℚ) (hx : ∀ i, |(A.mulVec x i:ℝ)| ≤ E₀) :
    |(x qNine:ℝ)| ≤ 362880 * (M^8 * E₀) := by
  obtain ⟨f,hf⟩ := full_minor A hr
  let B := A.submatrix f id
  let C₁ := B.updateCol qNine (B.mulVec x)
  have hC : C₁.det = x qNine * B.det := by
    have h := B.det_updateCol_sum qNine x
    have hb' : B.mulVec x = fun k ↦ ∑ i, x i • B k i := by
      funext k; simp [Matrix.mulVec,dotProduct,mul_comm]
    exact (show C₁ = B.updateCol qNine (fun k ↦ ∑ i, x i • B k i) by
      unfold C₁; rw [hb']) ▸ h
  have hcard : Fintype.card Nine = 9 := by decide
  have hprod (σ : Equiv.Perm Nine) :
      |((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ i, (C₁ (σ i) i:ℝ)| ≤ M^8 * E₀ := by
    have hsign : |((Equiv.Perm.sign σ : ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [abs_mul,hsign,one_mul,abs_prod,← prod_erase_mul _ _ (mem_univ qNine)]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · calc
        _ ≤ ∏ _i ∈ univ.erase qNine, M := by
          apply prod_le_prod (fun _ _ ↦ abs_nonneg _)
          intro i hi'
          have hn := (mem_erase.mp hi').1
          rw [show C₁ (σ i) i = B (σ i) i from Matrix.updateCol_ne hn]
          exact hb _ _ hn
        _ = M^8 := by rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,hcard]
    · rw [show C₁ (σ qNine) qNine = B.mulVec x (σ qNine) from Matrix.updateCol_self]
      exact hx (f (σ qNine))
  calc
    _ ≤ |(C₁.det:ℝ)| := by
      rw [hC,Rat.cast_mul,abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (det_lower B (fun i j ↦ hi _ _) hf)
    _ ≤ ∑ _σ : Equiv.Perm Nine, M^8 * E₀ := by
      rw [Matrix.det_apply']
      push_cast
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun σ _ ↦ hprod σ))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,hcard,nsmul_eq_mul]; norm_num

def total (n : ℕ) (i : Idx) := ∑ k ∈ range (n+1), G n i k

lemma total_Q (n : ℕ) : total n qIdx = Q n := by simp [total,G,Q]

lemma total_P (n : ℕ) : total n pIdx = P n := by
  simp only [total,G,H,P,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp
  ring

def reduced (n : ℕ) (i : Nine) : ℚ :=
  if i = qNine then Q n / primitiveQ n else total n i.val

lemma expand_reduced (n : ℕ) :
    insertPQ (primitiveQ n) (primitiveP n) (reduced n) = total n := by
  have ha : (primitiveQ n:ℚ) ≠ 0 := by exact_mod_cast (primitiveQ_pos n).ne'
  have he : (primitiveP n:ℚ) / (primitiveQ n:ℚ) = P n / Q n := Rat.num_div_den _
  funext i
  change (if h : i = pIdx then _ else _) = _
  split
  · subst i
    rw [total_P, reduced, if_pos rfl, ← mul_div_assoc, mul_comm, mul_div_assoc,
      he,mul_div_cancel₀ _ (Q_pos n).ne']
  · split
    · subst i
      rw [total_Q, reduced, if_pos rfl,mul_div_cancel₀ _ ha]
    · rename_i h h'
      rw [reduced, if_neg (show (⟨i,h⟩ : Nine) ≠ qNine from fun e ↦ h' (congrArg Subtype.val e))]

def form (n r : ℕ) (a : ℕ → Idx → ℤ) (l : ℕ) : (Idx → ℚ) →ₗ[ℚ] ℚ where
  toFun x := (r.factorial:ℚ) * pairing r (normalized a) (it (T n) l (fun _ ↦ x))
  map_add' x y := by
    rw [show (fun _ : ℕ ↦ x+y) = (fun _ ↦ x) + fun _ ↦ y from rfl,
      map_add,map_add,mul_add]
  map_smul' c x := by
    rw [show (fun _ : ℕ ↦ c • x) = c • fun _ ↦ x from rfl,map_smul,map_smul]
    simp [mul_left_comm]

lemma form_apply (n r : ℕ) (a : ℕ → Idx → ℤ) (l : ℕ) (x : Idx → ℚ) :
    form n r a l x = (r.factorial:ℚ) *
      pairing r (normalized a) (it (T n) l (fun _ ↦ x)) := rfl

lemma T_int {U : Table} (n l : ℕ) (hu : ∀ j i, IntegralQ (U j i)) :
    ∀ j i, IntegralQ (it (T n) l U j i) := by
  induction l with
  | zero => exact hu
  | succ l ih =>
    unfold IntegralQ at ih
    choose v hv using ih
    intro j i
    refine ⟨(j:ℤ)*v j i + step n (v j) (v (j+1)) i,?_⟩
    rw [it_succ,T_apply]
    simp only [step,hv]
    split_ifs <;> push_cast <;> rfl

lemma form_int (n r l : ℕ) (a : ℕ → Idx → ℤ) (x : Idx → ℚ) (hx : ∀ i, IntegralQ (x i)) :
    IntegralQ (form n r a l x) := by
  have hh := T_int (U := fun _ ↦ x) n l (fun _ ↦ hx)
  unfold IntegralQ at hh
  choose v hv using hh
  refine ⟨∑ j ∈ range (r+1), ∑ i, (r.factorial / j.factorial : ℕ) * (a j i * v j i),?_⟩
  change (r.factorial:ℚ) * (∑ j ∈ range (r+1), ∑ i,
    normalized a j i * it (T n) l (fun _ ↦ x) j i) = _
  rw [mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  have hd := Nat.factorial_dvd_factorial (show j ≤ r by simp at hj; omega)
  rw [mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [hv,normalized]
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Nat.cast_div hd (by positivity)]
  ring

lemma T_estimate {n j : ℕ} (hn : 20 ≤ n) (hj : j ≤ n) {u : Table} {M : ℝ}
    (hm : 0 ≤ M) (hu : ∀ i, |(u j i:ℝ)| ≤ M) (hv : ∀ i, |(u (j+1) i:ℝ)| ≤ M)
    (i : Idx) : |(T n u j i:ℝ)| ≤ (2*(n:ℝ))^10 * M := by
  let d : ℝ := 2*n
  let a : ℝ := n*((n:ℝ)+1)
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 40 ≤ d := by unfold d; linarith
  have hj' : (j:ℝ) ≤ d := by unfold d; linarith [show (j:ℝ) ≤ n by exact_mod_cast hj]
  have ha : a ≤ d^2 := by unfold a d; nlinarith
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have hd₄ : 1 ≤ d^4 := one_le_pow₀ (by linarith)
  have ha₄ : a ≤ d^4 := ha.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have haa : a^2 ≤ d^4 := (pow_le_pow_left₀ ha₀ ha 2).trans_eq (by ring)
  have bound (x c : ℝ) (hx : |x| ≤ M) (hc : 0 ≤ c) (hc' : c ≤ d^4) :
      -(d^4*M) ≤ c*x ∧ c*x ≤ d^4*M := by
    rw [← abs_le,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul hc' hx (abs_nonneg _) (by positivity)
  have h₁ := bound _ j (hu i) (by positivity)
    (hj'.trans (by simpa using pow_le_pow_right₀ (a := d) (by linarith) (show 1 ≤ 4 by decide)))
  have h₂ (k : Idx) := bound _ a (hv k) ha₀ ha₄
  have h₃ := bound _ (a^2) (hv (i.1,0)) (by positivity) haa
  have h₄ (k : Idx) := abs_le.mp ((hv k).trans (le_mul_of_one_le_left hm hd₄))
  have h₅ (k : Idx) := abs_le.mp ((hu k).trans (le_mul_of_one_le_left hm hd₄))
  have hbig : 40*(d^4*M) ≤ d^10*M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (calc
      _ ≤ d*d^4 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = d^5 := by ring
      _ ≤ d^10 := pow_le_pow_right₀ (by linarith) (by decide)) hm
  change _ ≤ d^10*M
  rw [T_apply,step]
  split
  · rename_i h
    push_cast
    rw [abs_le]
    constructor <;> linarith [h₅ (i.1,⟨i.2.val+1,by omega⟩),show 0 ≤ d^4*M by positivity]
  · dsimp only
    split <;> push_cast <;> rw [← show a = (n:ℝ)*(n+1) from rfl,abs_le] <;> constructor <;>
      linarith [h₂ (i.1,1),h₂ (i.1,2),h₂ (false,0),h₂ (false,1),
        h₄ (i.1,2),h₄ (i.1,3),h₄ (i.1,4),h₄ (false,1),h₄ (false,2),h₄ (false,3),
        h₅ (false,4),show 0 ≤ d^4*M by positivity]

lemma T_bound {n j l : ℕ} (hn : 20 ≤ n) (hj : j+l ≤ n)
    (x : Idx → ℚ) (hx : ∀ i, |(x i:ℝ)| ≤ 1) (i : Idx) :
    |(it (T n) l (fun _ ↦ x) j i:ℝ)| ≤ (2*(n:ℝ))^(10*l) := by
  induction l generalizing i j with
  | zero => simpa using hx i
  | succ l ih =>
    rw [it_succ,Nat.mul_succ,pow_add,mul_comm]
    exact T_estimate hn (by omega) (by positivity)
      (fun i ↦ ih (by omega) i) (fun i ↦ ih (by omega) i) i

lemma sum_cf {n j : ℕ} (hj : j ≤ n) :
    (∑ k ∈ range (2*n+1), cf n k) j = total n := by
  funext i
  simp only [Finset.sum_apply,cf]
  have he : 2*n+1 = j + (2*n+1-j) := by omega
  rw [he, sum_range_add]
  have hz : ∑ k ∈ range j, slide j (G n i) k = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [slide,not_le.mpr (mem_range.mp hk)]
  rw [hz,zero_add]
  simp only [slide,le_add_iff_nonneg_right,Nat.zero_le,↓reduceIte,Nat.add_sub_cancel_left]
  symm
  exact sum_subset (range_mono (show n+1 ≤ 2*n+1-j by omega)) fun k _ hk ↦
    G_out (by simp at hk;omega) i

lemma form_total {n r l : ℕ} (hl : r+l ≤ n) (a : ℕ → Idx → ℤ) :
    form n r a l (total n) = (r.factorial:ℚ) * ∑ k ∈ range (2*n+1),
      (k:ℚ)^l * combineRow n r (normalized a) k := by
  let P := pairing r (normalized a)
  have he : P (it (T n) l (fun _ ↦ total n)) =
      P (it (T n) l (∑ k ∈ range (2*n+1),cf n k)) := by
    change ∑ j ∈ range (r+1), ∑ i, normalized a j i * it (T n) l (fun _ ↦ total n) j i =
      ∑ j ∈ range (r+1), ∑ i, normalized a j i * it (T n) l (∑ k ∈ range (2*n+1),cf n k) j i
    apply sum_congr rfl
    intro j hj
    have hv := mem_range.mp hj
    rw [T_loc n l (fun _ ↦ total n) (∑ k ∈ range (2*n+1),cf n k) j
      (by intro k hk; exact (sum_cf (n := n) (j := k) (by omega)).symm)]
  rw [form_apply]
  congr 1
  refine he.trans ?_
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro k _
  rw [T_pow_cf,map_smul]
  rfl

open Real

def height (n r J : ℕ) : ℝ := exp (3000000*n) * (2*n)^(r+10*J)

lemma sum_size {α : Type} (s : Finset α) (f : α → ℚ) (B : ℝ)
    (h : ∀ i ∈ s, |(f i:ℝ)| ≤ B) : |((∑ i ∈ s, f i:ℚ):ℝ)| ≤ s.card * B := by
  rw [Rat.cast_sum,← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ h)

lemma row_size {n r : ℕ} (hr : 10*(r+1) ≤ n) (f : ℕ → Idx → ℚ)
    (B : ℝ) (hb : 0 ≤ B) (h : ∀ j ≤ r, ∀ i, |(f j i:ℝ)| ≤ B) :
    |((∑ j ∈ range (r+1),∑ i, f j i:ℚ):ℝ)| ≤ exp n * B := by
  have hi : (univ : Finset Idx).card = 10 := by simp [Idx]
  refine (sum_size _ _ ((univ : Finset Idx).card * B) (fun j hj ↦
    sum_size _ _ _ (fun i _ ↦ h j (by simp at hj;omega) i))).trans ?_
  rw [hi,card_range,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  exact le_trans (show ((r+1:ℕ):ℝ) * ((10:ℕ):ℝ) ≤ n by
    exact_mod_cast (show (r+1)*10 ≤ n by omega)) (by linarith [add_one_le_exp n])

lemma height_aux {n r l J : ℕ} (hr : r ≤ n) (hl : l ≤ 10*J) (hn : 20 ≤ n)
    {y : ℝ} (hy : |y| ≤ exp (2800020*n) * (2*n)^l) :
    |(r.factorial:ℝ) * y| ≤ height n r J := by
  have hh : 1 ≤ 2*(n:ℝ) := by
    have : (20:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [abs_mul,Nat.abs_cast]
  calc
    _ ≤ (2*(n:ℝ))^r * (exp (2800020*n)*(2*n)^l) :=
      mul_le_mul (by
        have hp : r.factorial ≤ (2*n)^r :=
          (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (by omega) r)
        exact_mod_cast hp) hy (abs_nonneg _) (by positivity)
    _ = exp (2800020*n) * ((2*(n:ℝ))^r * (2*n)^l) := by ring
    _ ≤ height n r J := by
      rw [height,pow_add]
      exact mul_le_mul (exp_le_exp.mpr (by linarith))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hl) (by positivity))
        (by positivity) (by positivity)

lemma form_bound {n r l J : ℕ} (hn : 20 ≤ n) (hr : 10*(r+1) ≤ n) (hj : r+J ≤ n)
    (hl : l ≤ J) {a : ℕ → Idx → ℤ} (ha : ∀ j i, |(a j i:ℝ)| ≤ exp (2800000*n))
    (x : Idx → ℚ) (hx : ∀ i, |(x i:ℝ)| ≤ 1) : |(form n r a l x:ℝ)| ≤ height n r J := by
  rw [form_apply,Rat.cast_mul,Rat.cast_natCast]
  apply height_aux (l := 10*l) (by omega) (by omega) hn
  refine (row_size hr (fun j i ↦ normalized a j i * it (T n) l (fun _ ↦ x) j i)
    (exp (2800000*n) * (2*n)^(10*l)) (by positivity) ?_).trans ?_
  · intro j hj' i
    rw [Rat.cast_mul,abs_mul]
    refine mul_le_mul ?_ (T_bound hn (by omega) x hx i) (abs_nonneg _) (by positivity)
    simp only [normalized,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos j)).trans (ha j i)
  · rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)

lemma scaled_term {n k j : ℕ} (hn : 20 ≤ n) (hk : k ≤ 2*n) (a : ℕ → Idx → ℤ)
    (ha : ∀ j i, |(a j i:ℝ)| ≤ exp (2800000*n)) (i : Idx) :
    |((normalized a j i * slide j (G n i) k * k.factorial : ℚ):ℝ)| ≤ exp (2800014*n) := by
  by_cases hj : j ≤ k
  · rw [slide,if_pos hj]
    by_cases h : k-j ≤ n
    · have he : normalized a j i * G n i (k-j) * k.factorial =
          (a j i:ℚ) * k.choose j * ((k-j).factorial * G n i (k-j)) := by
        rw [normalized,Nat.cast_choose ℚ hj]
        field_simp
      rw [he]
      push_cast
      simp only [abs_mul,Nat.abs_cast]
      have hb := choose_exp hk j
      push_cast at hb
      calc
        _ ≤ exp (2800000*n)*exp (2*n)*exp (12*n) :=
          mul_le_mul (mul_le_mul (ha j i) hb (by positivity) (by positivity))
            (G_bound hn h i) (by positivity) (by positivity)
        _ = _ := by rw [← exp_add,← exp_add];congr 1;ring
    simp [G_out (lt_of_not_ge h), (exp_pos _).le]
  simp [slide,hj,(exp_pos _).le]

lemma rem_size {n r m k : ℕ} (hn : 20 ≤ n) (hr : 10*(r+1) ≤ n) (hk : k ≤ 2*n)
    {a : ℕ → Idx → ℤ} (ha : ∀ j i, |(a j i:ℝ)| ≤ exp (2800000*n))
    (hz : ∀ i < m, combineRow n r (normalized a) i = 0) :
    |(combineRow n r (normalized a) k:ℝ)| * m.factorial ≤ exp (2800015*n) := by
  rcases lt_or_ge k m with h|h
  · rw [hz k h];simp [(exp_pos _).le]
  calc
    _ ≤ |(combineRow n r (normalized a) k:ℝ)| * k.factorial :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le h) (abs_nonneg _)
    _ = |((combineRow n r (normalized a) k * k.factorial : ℚ):ℝ)| := by
      rw [Rat.cast_mul, Rat.cast_natCast, abs_mul, Nat.abs_cast]
    _ ≤ exp n * exp (2800014*n) := by
      simp only [combineRow,sum_mul]
      exact row_size hr _ _ (by positivity) (fun j _ i ↦ scaled_term hn hk a ha i)
    _ = _ := by rw [← exp_add];congr 1;ring

lemma form_error {n r m l J : ℕ} (hn : 20 ≤ n) (hr : 10*(r+1) ≤ n) (hj : r+J ≤ n)
    (hl : l ≤ J) {a : ℕ → Idx → ℤ} (ha : ∀ j i, |(a j i:ℝ)| ≤ exp (2800000*n))
    (hz : ∀ i < m, combineRow n r (normalized a) i = 0) :
    |(form n r a l (total n):ℝ)| ≤ height n r J / m.factorial := by
  let y (k : ℕ) : ℚ := (k:ℚ)^l * combineRow n r (normalized a) k * m.factorial
  have hy : ∀ k ∈ range (2*n+1), |(y k:ℝ)| ≤ exp (2800015*n) * (2*n)^l := by
    intro k hk
    have h : k ≤ 2*n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [y,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,abs_mul,abs_pow,
      Nat.abs_cast,mul_assoc]
    rw [mul_comm (exp _)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _)
      (rem_size hn hr h ha hz) (by positivity) (by positivity)
  have hs := sum_size _ y _ hy
  rw [card_range] at hs
  have hs' : |((∑ k ∈ range (2*n+1), y k:ℚ):ℝ)| ≤ exp (2800020*n) * (2*n)^l := by
    refine hs.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ exp (2*n) * exp (2800015*n) := by
        exact mul_le_mul_of_nonneg_right (by push_cast; exact add_one_le_exp _) (by positivity)
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith
  rw [le_div_iff₀ (by positivity),form_total (by omega),Rat.cast_mul,Rat.cast_natCast]
  have hp := height_aux (r := r) (J := J) (by omega) (by omega) hn hs'
  unfold y at hp
  rw [← sum_mul,Rat.cast_mul,Rat.cast_natCast,← mul_assoc,abs_mul _ (m.factorial:ℝ),
    Nat.abs_cast] at hp
  exact hp

def lattice (n r J : ℕ) (a : ℕ → Idx → ℤ) : Matrix (Fin J) Nine ℚ :=
  LinearMap.toMatrix' (LinearMap.pi fun l : Fin J ↦
    (form n r a l).comp (insertPQ (primitiveQ n) (primitiveP n)))

lemma lattice_int (n r J : ℕ) (a : ℕ → Idx → ℤ) (l : Fin J) (i : Nine) :
    IntegralQ (lattice n r J a l i) := by
  rw [lattice, LinearMap.toMatrix'_apply]
  apply form_int
  intro j
  simp only [insertPQ,LinearMap.coe_mk, AddHom.coe_mk,Pi.single_apply]
  split_ifs <;> simp [IntegralQ] <;> exact ⟨_,rfl⟩

/-- Quantitative obstruction.  No bound on the primitive numerator is used. -/
theorem denom_estimate {n r m t K : ℕ} (hn : 12*(r+t)+50 < n)
    (hm : 5*r+4 < m) (hm' : 100001*m ≤ 100000*(10*(r+1)))
    (ht : m+K ≤ r+t+10) (hk : 10*r+90 < m+K) (hj : r+(K+10) ≤ n) :
    (Q n:ℝ) / primitiveQ n ≤ 362880 * (height n r (K+10)^8 *
      (height n r (K+10) / m.factorial)) := by
  obtain ⟨a,ha,hz,hs⟩ := pade_rank hn hm hm'
  let A := lattice n r (K+10) a
  have he (y : Nine → ℚ) (i : Fin (K+10)) :
      A.mulVec y i = form n r a i (insertPQ (primitiveQ n) (primitiveP n) y) := by
    unfold A lattice
    rw [LinearMap.toMatrix'_mulVec];rfl
  have hi : ∀ y, A.mulVec y = 0 → y = 0 := by
    intro y hy
    apply insert_inj (a := (primitiveQ n:ℚ)) (by exact_mod_cast (primitiveQ_pos n).ne')
      (primitiveP n)
    apply specialize hz hs ht hk
    intro l hl
    have he' := he y ⟨l,hl⟩
    rw [hy,Pi.zero_apply,form_apply] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left (by positivity)
  have hb (i : Fin (K+10)) (j : Nine) (hj' : j ≠ qNine) : |(A i j:ℝ)| ≤ height n r (K+10) := by
    unfold A lattice
    rw [LinearMap.toMatrix'_apply]
    apply form_bound (by omega) (by omega) hj i.isLt.le ha
    intro k
    rw [insert_small _ _ j hj']
    split <;> simp
  have hx (i : Fin (K+10)) : |(A.mulVec (reduced n) i:ℝ)| ≤
      height n r (K+10) / m.factorial := by
    rw [he,expand_reduced]
    exact form_error (by omega) (by omega) hj i.isLt.le ha hz
  have hd := cramer_bound A (lattice_int n r (K+10) a) hi hb (reduced n) hx
  rw [reduced,if_pos rfl,Rat.cast_div,Rat.cast_natCast] at hd
  exact (le_abs_self _).trans hd

/-! Take r = 10000 b, m = 99999 b and K = 2 b.  The nine
height factors use at most 90270 b powers of 2n, compared to
the 99998 b powers of b available in m!. -/
lemma factorial_margin {n b d m : ℕ} (hb : exp 1000000000000000 ≤ (b:ℝ))
    (hn : n ≤ 4000000*b) (hd : d ≤ n) (hm : b+d+b ≤ m) :
    exp (28000000*n) * (2*(n:ℝ))^d ≤ m.factorial := by
  have hb₁ : 1 ≤ (b:ℝ) := (one_le_exp (by norm_num)).trans hb
  have hn' : (n:ℝ) ≤ 4000000*b := by exact_mod_cast hn
  have hh : 2*(n:ℝ) ≤ exp 8000000 * b := by
    have he : (8000000:ℝ) ≤ exp 8000000 := by linarith [add_one_le_exp 8000000]
    exact le_trans (by linarith : 2*(n:ℝ) ≤ 8000000*b)
      (mul_le_mul_of_nonneg_right he (by positivity))
  have hc : exp (28000000*n) * exp 8000000 ^ d ≤ (b:ℝ)^b := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hb b)
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith [show (d:ℝ) ≤ n by exact_mod_cast hd]
  calc
    _ ≤ exp (28000000*n) * (exp 8000000 * b)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _ ≤ (b:ℝ)^(b+d) := by
      rw [mul_pow,← mul_assoc,pow_add]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (b:ℝ)^(m-b) := pow_le_pow_right₀ hb₁ (by omega)
    _ ≤ m.factorial := by
      have hf : b^(m-b) ≤ m.factorial :=
        (le_mul_of_one_le_left (Nat.zero_le _) (Nat.factorial_pos b)).trans
          (Nat.factorial_mul_pow_sub_le_factorial (by omega))
      exact_mod_cast hf

lemma large_denominator {n b : ℕ} (hb : exp 1000000000000000 ≤ (b:ℝ))
    (hb' : 100 ≤ b) (hn : 2000000*b ≤ n) (hn' : n ≤ 4000000*b) :
    (Q n:ℝ) / primitiveQ n ≤ exp (-(10*(n:ℝ))) := by
  let r := 10000*b
  let K := 2*b
  let m := 99999*b
  let t := m+K
  have h := denom_estimate (n := n) (r := r) (K := K) (m := m) (t := t)
    (by unfold t m K r;omega) (by unfold r m;omega) (by unfold r m;omega)
    (by unfold t;omega) (by unfold r K m;omega) (by unfold r K;omega)
  apply h.trans
  have hn₀ : 362880 ≤ (n:ℝ) := by exact_mod_cast (show 362880 ≤ n by omega)
  have he : (362880:ℝ) ≤ exp n := by linarith [add_one_le_exp n]
  let d := 9*(r+10*(K+10))
  have hf := factorial_margin (d := d) (m := m) hb hn'
    (by unfold d r K;omega) (by unfold d r K m;omega)
  rw [← mul_div_assoc,← mul_div_assoc,exp_neg,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  let Y := height n r (K+10)
  calc
    _ = 362880 * (Y^9) * exp (10*n) := by rw [show Y^9 = Y^8*Y from pow_succ Y 8]
    _ = (362880 * exp (3000000*n)^9 * exp (10*n)) * (2*n)^d := by
      unfold Y height d
      rw [mul_pow,Nat.mul_comm 9,pow_mul]
      ring
    _ ≤ exp (28000000*n) * (2*n)^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ exp (3000000*n)^9 by positivity))
        (exp_pos _).le).trans ?_
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      push_cast;linarith
    _ ≤ _ := hf

lemma envelope_lower {n : ℕ} (hn : 20 ≤ n) :
    exp (-(10*(n:ℝ))) ≤ fModel n := by
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hs : scale n ≤ n := (rpow_le_rpow_of_exponent_le hn₁
    (by norm_num : (4/5:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hu : subscale n ≤ n := (rpow_le_rpow_of_exponent_le hn₁
    (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hs₀ : 0 < scale n := rpow_pos_of_pos (by positivity) _
  have hu₀ : 0 < subscale n := rpow_pos_of_pos (by positivity) _
  have he : (n:ℝ) ≤ exp n := by linarith [add_one_le_exp n]
  have hp : Real.pi ≤ exp n := by linarith [Real.pi_lt_four]
  have hq : Real.sqrt 5 ≤ exp n :=
    (Real.sqrt_le_iff.mpr (by norm_num : (0:ℝ) ≤ 3 ∧ 5 ≤ (3:ℝ)^2)).trans (by linarith)
  have hd : Real.pi * Real.sqrt 5 * scale n^2 ≤ exp (4*n) := by
    calc
      _ ≤ exp n * exp n * exp n ^ 2 := by gcongr; exact hs.trans he
      _ = _ := by rw [← exp_nat_mul,← exp_add,← exp_add];congr 1;push_cast;ring
  unfold fModel
  rw [show -(10*(n:ℝ)) = -6*n-4*n by ring, exp_sub]
  refine div_le_div₀ (by positivity) ?_ (by positivity) hd
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos theta) hs₀.le,
    mul_le_mul_of_nonneg_left (cos_le_one (3*theta)) hu₀.le]

theorem obstruction {n : ℕ} (hn : 2000000 * (100 + ⌈exp 1000000000000000⌉₊) ≤ n) :
    1 ≤ primitiveScale n * fModel n := by
  let b := n / 2000000
  have hb : 100 + ⌈exp 1000000000000000⌉₊ ≤ b :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm])
  have he : exp 1000000000000000 ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈exp 1000000000000000⌉₊ ≤ b by omega))
  have hl : 2000000*b ≤ n := by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have hu : n ≤ 4000000*b := by
    have ht : n < 2000000*(b+1) := Nat.lt_mul_div_succ n (by decide)
    omega
  have h := (large_denominator he (by omega) hl hu).trans (envelope_lower (by omega))
  have hq : (0:ℝ) < Q n := by exact_mod_cast Q_pos n
  have hp : (0:ℝ) < primitiveQ n := by exact_mod_cast primitiveQ_pos n
  rw [primitiveScale,div_mul_eq_mul_div,one_le_div hq,mul_comm]
  exact (div_le_iff₀ hp).mp h

end PS6ae

theorem solution : ¬ (PrimitiveSaving) := by
  apply PS6ae.not_primitiveSaving_of_eventually_ge 1 zero_lt_one
    (2000000 * (100 + ⌈Real.exp 1000000000000000⌉₊))
  intro n hn
  exact PS6ae.obstruction (hn.trans (Nat.le_succ n))
