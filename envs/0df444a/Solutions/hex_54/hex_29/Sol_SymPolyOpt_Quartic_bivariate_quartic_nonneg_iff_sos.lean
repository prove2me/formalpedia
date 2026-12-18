-- Prove2me | solution 1 for SymPolyOpt.Quartic.bivariate_quartic_nonneg_iff_sos
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:59:58.070171+00:00
-- url     : https://prove2.me/submissions/bc012766-4959-484d-97e2-0b55c01fc1ef

import Mathlib

namespace QuarticProof

open Filter Topology

private lemma extend_nonneg {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ)
    (h : ∀ x, x ≠ a → 0 ≤ f x) (x : ℝ) : 0 ≤ f x := by
  by_cases hx : x = a
  · subst x
    exact ge_of_tendsto (hf.continuousWithinAt (s := {a}ᶜ) (x := a)).tendsto
      (Filter.eventually_of_mem self_mem_nhdsWithin h)
  exact h x hx

section Univariate
open Polynomial

-- A nonreal root of a real quadratic determines a divisibility test.
private lemma quad_dvd {a f : ℝ[X]} {w : ℂ} (hw : w.im ≠ 0)
    (ha : a.natDegree = 2) (hz : aeval w a = 0) (hf : aeval w f = 0) : a ∣ f := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  let r := f % a
  have he : r + a * (f / a) = f := EuclideanDomain.mod_add_div f a
  have hr : aeval w r = 0 := by
    simpa only [map_add, map_mul, hz, hf, zero_mul, add_zero] using congrArg (aeval w) he
  have hd : r.degree ≤ 1 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    have h := (degree_mod_lt f ha0).trans_le degree_le_natDegree
    rw [ha] at h
    have hn : r.natDegree ≤ 1 := Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hr0).mpr h)
    simpa using degree_le_of_natDegree_le hn
  have hr0 : r = 0 := by
    rw [eq_X_add_C_of_degree_le_one hd, map_add, map_mul, aeval_X, aeval_C, aeval_C] at hr
    change (r.coeff 1 : ℂ) * w + r.coeff 0 = 0 at hr
    have h1 : r.coeff 1 = 0 := by
      have hi := congrArg Complex.im hr
      simp at hi
      exact hi.resolve_right hw
    have h0 : r.coeff 0 = 0 := by simpa [h1] using hr
    rw [eq_X_add_C_of_degree_le_one hd, h1, h0, map_zero, zero_mul, zero_add]
  exact ⟨f / a, by simpa [hr0] using he.symm⟩

private noncomputable def rootPair (w : ℂ) : ℝ[X] :=
  (X - C w.re) ^ 2 + C w.im ^ 2

private lemma pair_degree (w : ℂ) : (rootPair w).natDegree = 2 := by
  unfold rootPair
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, natDegree_X_sub_C]
  · norm_num

private lemma pair_root (w : ℂ) : aeval w (rootPair w) = 0 := by
  simp only [rootPair, map_add, map_pow, map_sub, aeval_X, aeval_C]
  change (w - (w.re : ℂ)) ^ 2 + (w.im : ℂ) ^ 2 = 0
  rw [show w - (w.re : ℂ) = w.im * Complex.I by linear_combination -Complex.re_add_im w,
    mul_pow, Complex.I_sq]
  ring

-- A real root is a minimum, so occurs at least twice.
private lemma real_pair_dvd {f : ℝ[X]} (hf : ∀ x, 0 ≤ f.eval x)
    (x : ℝ) (hx : f.eval x = 0) : (X - C x) ^ 2 ∣ f := by
  have hm : IsLocalMin (fun t => f.eval t) x :=
    Filter.Eventually.of_forall fun t => hx.le.trans (hf t)
  have hd := hm.hasDerivAt_eq_zero (f.hasDerivAt x)
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot x from hx)
  have hg0 : g.IsRoot x := by
    rw [hg, derivative_mul] at hd
    simpa [IsRoot.def] using hd
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hg0
  exact ⟨q, by rw [hg, hq, sq, mul_assoc]⟩

private lemma split_pair {f : ℝ[X]} (hf : ∀ x, 0 ≤ f.eval x) (hd : 0 < f.natDegree) :
    ∃ (w : ℂ) (g : ℝ[X]), f = rootPair w * g ∧ (∀ x, 0 ≤ g.eval x) ∧
      f.natDegree = 2 + g.natDegree := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  have hdiv : rootPair w ∣ f := by
    by_cases hi : w.im = 0
    · have he : algebraMap ℝ ℂ w.re = w := by
        change (w.re : ℂ) = w
        simpa [hi] using Complex.re_add_im w
      have hroot : f.eval w.re = 0 := by
        apply Complex.ofReal_injective
        change algebraMap ℝ ℂ (f.eval w.re) = _
        rw [← eval₂_at_apply, he]
        simpa [aeval_def] using hw
      simpa [rootPair, hi] using real_pair_dvd hf w.re hroot
    exact quad_dvd hi (pair_degree w) (pair_root w) hw
  obtain ⟨g, hg⟩ := hdiv
  refine ⟨w, g, hg, extend_nonneg g.continuous w.re ?_, ?_⟩
  · intro x hx
    have hp := hf x
    rw [hg, eval_mul] at hp
    have ht : 0 < (rootPair w).eval x := by
      simp only [rootPair, eval_add, eval_pow, eval_sub, eval_X, eval_C]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hp ht
  · have hne : rootPair w * g ≠ 0 := by
      rw [← hg]; intro h; simp [h] at hd
    rw [hg, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), pair_degree]

private lemma two_squares (f : ℝ[X]) (hf : ∀ x, 0 ≤ f.eval x) :
    ∃ p q : ℝ[X], f = p ^ 2 + q ^ 2 := by
  induction f using WellFounded.induction (measure (fun p : ℝ[X] => p.natDegree)).wf with
  | h f ih =>
    by_cases hd : f.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hd
      have hn : 0 ≤ f.coeff 0 := by rw [coeff_zero_eq_eval_zero]; exact hf 0
      exact ⟨C (Real.sqrt (f.coeff 0)), 0, by rw [zero_pow (by decide : 2 ≠ 0),
        add_zero, ← map_pow, Real.sq_sqrt hn]; exact he⟩
    obtain ⟨w, g, hg, hng, hdeg⟩ := split_pair hf (Nat.pos_of_ne_zero hd)
    obtain ⟨p, q, hp⟩ := ih g (show g.natDegree < f.natDegree by omega) hng
    refine ⟨(X - C w.re) * p - C w.im * q, (X - C w.re) * q + C w.im * p, ?_⟩
    rw [hg, hp, rootPair]
    ring

-- The top coefficients of real squares cannot cancel.
private lemma squares_degree (p q : ℝ[X]) :
    2 * p.natDegree ≤ (p ^ 2 + q ^ 2).natDegree := by
  rcases lt_trichotomy p.natDegree q.natDegree with h | h | h
  · rw [add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp only [natDegree_pow] <;> omega
  · by_cases hp : p = 0
    · simp [hp]
    rw [two_mul, sq, sq]
    apply le_natDegree_of_ne_zero
    rw [coeff_add, coeff_mul_degree_add_degree, h, coeff_mul_degree_add_degree]
    exact ne_of_gt (add_pos_of_pos_of_nonneg
      (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hp)) (mul_self_nonneg _))
  · rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp only [natDegree_pow] <;> omega

-- If P² + Q² = B² over ℂ, project (P,Q) onto B using a real contraction.
private lemma real_projection (P Q B : ℂ) (h : P ^ 2 + Q ^ 2 = B ^ 2) :
    ∃ r s : ℝ, r ^ 2 + s ^ 2 ≤ 1 ∧ (r : ℂ) * P + s * Q = B := by
  by_cases hb : B = 0
  · exact ⟨0, 0, by norm_num, by simp [hb]⟩
  let u := P / B
  let v := Q / B
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    rw [div_pow, div_pow, ← add_div, h, div_self (pow_ne_zero _ hb)]
  have hr := congrArg Complex.re huv
  have hi := congrArg Complex.im huv
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.add_im, Complex.mul_im, Complex.one_im] at hr hi
  let d := u.re ^ 2 + v.re ^ 2
  have hd : 1 ≤ d := by unfold d; nlinarith [sq_nonneg u.im, sq_nonneg v.im]
  have hd0 : 0 < d := by linarith
  refine ⟨u.re / d, v.re / d, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
    change d ≤ 1 * d ^ 2
    nlinarith
  · have he : (u.re : ℂ) * u + v.re * v = d := by
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> unfold d at * <;> linarith
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [Complex.ofReal_div, Complex.ofReal_div]
    dsimp only [u, v] at he
    field_simp at he ⊢
    linear_combination he

private lemma minor {a b c : ℝ[X]} {w : ℂ} (ha : aeval w a = 0)
    (hn : ∀ x, (b.eval x) ^ 2 ≤ a.eval x * c.eval x) :
    ∃ d : ℝ[X], aeval w d = -Complex.I * aeval w b ∧
      ∀ x, (b.eval x) ^ 2 + (d.eval x) ^ 2 ≤ a.eval x * c.eval x := by
  obtain ⟨p, q, he⟩ := two_squares (a * c - b ^ 2) (by
    intro x; simpa only [eval_sub, eval_mul, eval_pow] using sub_nonneg.mpr (hn x))
  have h : (aeval w p) ^ 2 + (aeval w q) ^ 2 = (-Complex.I * aeval w b) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_add, ← he, map_sub, map_mul, ha, map_pow,
      mul_pow, neg_sq, Complex.I_sq]
    ring
  obtain ⟨r, s, hrs, hw⟩ := real_projection _ _ _ h
  refine ⟨C r * p + C s * q, ?_, fun x => ?_⟩
  · rw [map_add, map_mul, map_mul, aeval_C, aeval_C]
    exact hw
  · have hx := congrArg (eval x) he
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C] at hx ⊢
    nlinarith only [hx, sq_nonneg (r * q.eval x - s * p.eval x),
      mul_nonneg (sub_nonneg.mpr hrs) (add_nonneg (sq_nonneg (p.eval x)) (sq_nonneg (q.eval x)))]

private def Completion (a b c : ℝ[X]) : Prop :=
  ∃ l m u v : ℝ[X], a = l ^ 2 + m ^ 2 ∧ b = l * u + m * v ∧
    ∀ x, (u.eval x) ^ 2 + (v.eval x) ^ 2 ≤ c.eval x

private lemma square_case {a b c l : ℝ[X]} (ha : a = l ^ 2) (hb : l ∣ b)
    (t : ℝ) (hl : ∀ x, x ≠ t → l.eval x ≠ 0)
    (hn : ∀ x, (b.eval x) ^ 2 ≤ a.eval x * c.eval x) : Completion a b c := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨l, 0, u, 0, by simp [ha], by simp [hu], ?_⟩
  have h := extend_nonneg (c.continuous.sub (u.continuous.pow 2)) t (by
    intro x hx
    have hx' := hn x
    rw [ha, hu, eval_mul, eval_pow, mul_pow] at hx'
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hx' (sq_pos_of_ne_zero (hl x hx))))
  intro x
  simpa using sub_nonneg.mp (h x)

-- The prescribed minor makes both Cramer numerators vanish at w.
private lemma positive_case {a b c l m : ℝ[X]} {w : ℂ} (hw : w.im ≠ 0)
    (ha : a = l ^ 2 + m ^ 2) (hd : a.natDegree = 2) (hz : aeval w a = 0)
    (hl : aeval w l = Complex.I * aeval w m) (hp : ∀ x, 0 < a.eval x)
    (hn : ∀ x, (b.eval x) ^ 2 ≤ a.eval x * c.eval x) : Completion a b c := by
  obtain ⟨d, hzd, hbd⟩ := minor hz hn
  have hu : a ∣ l * b + m * d := by
    apply quad_dvd hw hd hz
    rw [map_add, map_mul, map_mul, hl, hzd]
    ring
  have hv : a ∣ m * b - l * d := by
    apply quad_dvd hw hd hz
    rw [map_sub, map_mul, map_mul, hl, hzd]
    linear_combination (aeval w m * aeval w b) * Complex.I_sq
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  have ha0 : a ≠ 0 := by intro h; simp [h] at hd
  have he : b = l * u + m * v := by
    apply mul_left_cancel₀ ha0
    linear_combination l * hu + m * hv + b * ha
  have hf : d = m * u - l * v := by
    apply mul_left_cancel₀ ha0
    linear_combination m * hu - l * hv + d * ha
  refine ⟨l, m, u, v, ha, he, fun x => ?_⟩
  apply le_of_mul_le_mul_left _ (hp x)
  refine le_trans (le_of_eq ?_) (hbd x)
  rw [ha, he, hf]
  simp only [eval_add, eval_sub, eval_pow, eval_mul]
  ring

private lemma complete {a b c : ℝ[X]} (hd : a.natDegree ≤ 2)
    (ha : ∀ x, 0 ≤ a.eval x) (hc : ∀ x, 0 ≤ c.eval x)
    (hn : ∀ x, (b.eval x) ^ 2 ≤ a.eval x * c.eval x) : Completion a b c := by
  by_cases h0 : a = 0
  · have hb : b = 0 := by
      apply Polynomial.funext
      intro x
      have h := hn x
      rw [h0, eval_zero, zero_mul] at h
      rw [eval_zero]
      nlinarith
    exact ⟨0, 0, 0, 0, by simp [h0], by simp [hb], by simpa using hc⟩
  by_cases hd0 : a.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hd0
    have hk : 0 < a.coeff 0 := by
      refine lt_of_le_of_ne (by rw [coeff_zero_eq_eval_zero]; exact ha 0) ?_
      intro h
      apply h0
      exact he.trans (by rw [← h, map_zero])
    have hs := (Real.sqrt_pos.mpr hk).ne'
    apply square_case (l := C (Real.sqrt (a.coeff 0))) _ _ 0 _ hn
    · rw [← map_pow, Real.sq_sqrt hk.le]; exact he
    · exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs)).dvd
    · intro x _; rw [eval_C]; exact hs
  obtain ⟨w, g, hag, hg, hdg⟩ := split_pair ha (Nat.pos_of_ne_zero hd0)
  have he := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  let k := g.coeff 0
  have hk : 0 < k := by
    refine lt_of_le_of_ne (by unfold k; rw [coeff_zero_eq_eval_zero]; exact hg 0) ?_
    intro h
    apply h0
    rw [hag, he, show g.coeff 0 = 0 from h.symm, map_zero, mul_zero]
  let s := Real.sqrt k
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  let l : ℝ[X] := (X - C w.re) * C s
  let m : ℝ[X] := C w.im * C s
  have hform : a = l ^ 2 + m ^ 2 := by
    rw [hag, he, rootPair]
    dsimp only [l, m]
    rw [mul_pow, mul_pow, ← map_pow C s, show s ^ 2 = k from Real.sq_sqrt hk.le, add_mul]
  by_cases hi : w.im = 0
  · have hal : a = l ^ 2 := by simpa [m, hi] using hform
    have hb : b.IsRoot w.re := by
      have h := hn w.re
      simp [hal, l] at h
      exact show b.eval w.re = 0 by nlinarith
    apply square_case hal _ w.re _ hn
    · obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hb
      obtain ⟨r, hr⟩ := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs)).dvd (a := q)
      exact ⟨r, by rw [hq, hr, ← mul_assoc]⟩
    · intro x hx
      simpa [l] using And.intro (sub_ne_zero.mpr hx) hs
  · have hz : aeval w a = 0 := by rw [hag, map_mul, pair_root, zero_mul]
    apply positive_case hi hform (by omega) hz _ _ hn
    · simp only [l, m, map_mul, map_sub, aeval_X, aeval_C]
      change (w - (w.re : ℂ)) * s = Complex.I * (w.im * (s : ℂ))
      linear_combination -(s : ℂ) * Complex.re_add_im w
    · intro x
      rw [hform, eval_add, eval_pow, eval_pow]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by simp [m, hi, hs]))

private lemma top_square {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    (p ^ 2).coeff (2 * n) = (p.coeff n) ^ 2 := by
  rcases h.eq_or_lt with h | h
  · rw [← h, sq, two_mul, coeff_mul_degree_add_degree, coeff_natDegree, sq]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega),
      coeff_eq_zero_of_natDegree_lt h]
    norm_num

private lemma four_degrees {u v p q : ℝ[X]}
    (h : (u ^ 2 + v ^ 2 + (p ^ 2 + q ^ 2)).natDegree ≤ 4) :
    u.natDegree ≤ 2 ∧ v.natDegree ≤ 2 ∧ p.natDegree ≤ 2 ∧ q.natDegree ≤ 2 := by
  let n := max (max u.natDegree v.natDegree) (max p.natDegree q.natDegree)
  suffices n ≤ 2 by unfold n at this; omega
  by_contra! hn
  have he := natDegree_le_iff_coeff_eq_zero.mp h (2 * n) (by omega)
  simp only [coeff_add, top_square (p := u) (n := n) (by unfold n; omega),
    top_square (p := v) (n := n) (by unfold n; omega),
    top_square (p := p) (n := n) (by unfold n; omega),
    top_square (p := q) (n := n) (by unfold n; omega)] at he
  have hn' : u.natDegree = n ∨ v.natDegree = n ∨ p.natDegree = n ∨ q.natDegree = n := by
    unfold n; omega
  have nz (f : ℝ[X]) (hf : f.natDegree = n) : f.coeff n ≠ 0 := by
    rw [← hf, coeff_natDegree, leadingCoeff_ne_zero]
    intro hz; simp [hz] at hf; omega
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at he
  rcases hn' with hu | hv | hp | hq
  · exact nz u hu (eq_zero_of_pow_eq_zero he.1.1)
  · exact nz v hv (eq_zero_of_pow_eq_zero he.1.2)
  · exact nz p hp (eq_zero_of_pow_eq_zero he.2.1)
  · exact nz q hq (eq_zero_of_pow_eq_zero he.2.2)

private lemma quad_sos {a b c : ℝ[X]} (ha : a.natDegree ≤ 2) (hc : c.natDegree ≤ 4)
    (hn : ∀ t z : ℝ, 0 ≤ a.eval t * z ^ 2 + 2 * b.eval t * z + c.eval t) :
    ∃ l m u v p q : ℝ[X], l.natDegree ≤ 1 ∧ m.natDegree ≤ 1 ∧
      u.natDegree ≤ 2 ∧ v.natDegree ≤ 2 ∧ p.natDegree ≤ 2 ∧ q.natDegree ≤ 2 ∧
      ∀ t z : ℝ, a.eval t * z ^ 2 + 2 * b.eval t * z + c.eval t =
        (l.eval t * z + u.eval t) ^ 2 + (m.eval t * z + v.eval t) ^ 2 +
        ((p.eval t) ^ 2 + (q.eval t) ^ 2) := by
  have hc' (t : ℝ) : 0 ≤ c.eval t := by simpa using hn t 0
  have ha' (t : ℝ) : 0 ≤ a.eval t := by
    have hd := discrim_le_zero (a := a.eval t) (b := 2 * b.eval t) (c := c.eval t + 1)
      (fun z => by nlinarith [hn t z])
    unfold discrim at hd
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos h (show 0 < c.eval t + 1 by linarith [hc' t])]
  have hd (t : ℝ) : (b.eval t) ^ 2 ≤ a.eval t * c.eval t := by
    have h := discrim_le_zero (a := a.eval t) (b := 2 * b.eval t) (c := c.eval t)
      (fun z => by simpa only [sq] using hn t z)
    unfold discrim at h
    linarith
  obtain ⟨l, m, u, v, hl, hm, huv⟩ := complete ha ha' hc' hd
  obtain ⟨p, q, hp⟩ := two_squares (c - (u ^ 2 + v ^ 2)) (by
    intro t; rw [eval_sub, eval_add, eval_pow, eval_pow]; exact sub_nonneg.mpr (huv t))
  have hq : c = u ^ 2 + v ^ 2 + (p ^ 2 + q ^ 2) := by rw [← hp]; ring
  rw [hl] at ha
  rw [hq] at hc
  have dl := (squares_degree l m).trans ha
  rw [add_comm] at ha
  have dm := (squares_degree m l).trans ha
  obtain ⟨du, dv, dp, dq⟩ := four_degrees hc
  refine ⟨l, m, u, v, p, q, by omega, by omega, du, dv, dp, dq, fun t z => ?_⟩
  rw [hl, hm, hq]
  simp only [eval_add, eval_pow, eval_mul]
  ring

end Univariate

private abbrev Space := Fin 3 → ℝ

-- Keep homogeneity and the degree of every affine restriction together.
private inductive Form : ℕ → (Space → ℝ) → Prop
  | zero (n : ℕ) : Form n 0
  | const (c : ℝ) : Form 0 (fun _ => c)
  | add {n : ℕ} {F G : Space → ℝ} : Form n F → Form n G → Form n (F + G)
  | mul {n : ℕ} {F : Space → ℝ} : Form n F → (i : Fin 3) → Form (n + 1) (fun x => F x * x i)

private lemma Form.cont {n : ℕ} {F : Space → ℝ} (h : Form n F) : Continuous F := by
  induction h with
  | zero => exact continuous_const
  | const => exact continuous_const
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ i ih => exact ih.mul (continuous_apply i)

private lemma Form.scale {n : ℕ} {F : Space → ℝ} (h : Form n F) (a : ℝ) (x : Space) :
    F (a • x) = a ^ n * F x := by
  induction h with
  | zero => simp
  | const => simp
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂, mul_add]
  | mul _ i ih => simp only [ih, Pi.smul_apply, smul_eq_mul, pow_succ]; ring

private lemma Form.mul_pow {n : ℕ} {F : Space → ℝ} (h : Form n F) (i : Fin 3) (k : ℕ) :
    Form (n + k) (fun x => F x * x i ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [← Nat.add_assoc, pow_succ, ← mul_assoc] using ih.mul i

private lemma reduce_to_zero {F : Space → ℝ} (h : Form 4 F) (hn : ∀ x, 0 ≤ F x) :
    ∃ (p : Space) (i : Fin 3) (m : ℝ) (G : Space → ℝ),
      p i ≠ 0 ∧ 0 ≤ m ∧ Form 4 G ∧ (∀ x, 0 ≤ G x) ∧ G p = 0 ∧
      ∀ x, F x = G x + m * x i ^ 4 := by
  obtain ⟨p, hp, hmin⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) h.cont.continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hp
  obtain ⟨i, hi⟩ : ∃ i, ‖p i‖ = 1 := by
    by_contra! hne
    have hlt := (pi_norm_lt_iff (x := p) zero_lt_one).mpr fun i =>
      lt_of_le_of_ne ((norm_le_pi_norm p i).trans_eq hp) (hne i)
    exact hlt.ne hp
  rw [Real.norm_eq_abs] at hi
  have hi4 : p i ^ 4 = 1 := by rw [← (show Even 4 by decide).pow_abs, hi, one_pow]
  let G := F + fun x => (-F p) * x i ^ 4
  refine ⟨p, i, F p, G, by intro hz; simp [hz] at hi, hn p,
    h.add ((Form.const (-F p)).mul_pow i 4), ?_, ?_, ?_⟩
  · intro x
    have hg : F p * x i ^ 4 ≤ F x := by
      by_cases hx : x = 0
      · simpa [hx] using hn 0
      have hm : F p ≤ F (NormedSpace.normalize x) :=
        hmin (by rw [Metric.mem_sphere, dist_zero_right, NormedSpace.norm_normalize hx])
      calc
        _ ≤ F p * ‖x‖ ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (hn p)
          rw [← (show Even 4 by decide).pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _
        _ ≤ F (NormedSpace.normalize x) * ‖x‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
        _ = F x := by rw [mul_comm, ← h.scale, NormedSpace.norm_smul_normalize]
    change 0 ≤ F x + -F p * x i ^ 4
    linarith
  · simp [G, hi4]
  · intro x; simp [G]

section Chart
open Polynomial

private lemma Form.chart {n : ℕ} {F : Space → ℝ} (h : Form n F) (u v p : Space) :
    ∃ a : ℕ → ℝ[X], (∀ j, n < j → a j = 0) ∧ (∀ j, (a j).natDegree ≤ n - j) ∧
      a n = C (F p) ∧ ∀ t z : ℝ,
      F (t • u + v + z • p) = ∑ j ∈ Finset.range (n + 1), (a j).eval t * z ^ j := by
  induction h with
  | zero n => exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  | const c =>
    refine ⟨fun j => if j = 0 then C c else 0, ?_, ?_, by simp, by simp⟩
    · intro j hj; simp [hj.ne']
    · intro j; by_cases hj : j = 0 <;> simp [hj]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a, az, ad, ap, ha⟩ := ih₁
    obtain ⟨b, bz, bd, bp, hb⟩ := ih₂
    refine ⟨fun j => a j + b j, fun j hj => by simp [az j hj, bz j hj],
      fun j => natDegree_add_le_of_degree_le (ad j) (bd j), by simp [ap, bp], ?_⟩
    intro t z
    simp only [Pi.add_apply, ha, hb, eval_add, add_mul, Finset.sum_add_distrib]
  | @mul n F _ i ih =>
    obtain ⟨a, az, ad, ap, ha⟩ := ih
    let r : ℝ[X] := X * C (u i) + C (v i)
    have dr : r.natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le _ (by simp)
      exact natDegree_mul_le.trans (by simp)
    let b (j : ℕ) := if j = 0 then (0 : ℝ[X]) else a (j - 1) * C (p i)
    refine ⟨fun j => a j * r + b j, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp [b, az j (by omega), az (j-1) (by omega)]
    · intro j
      apply natDegree_add_le_of_degree_le
      · by_cases hj : n < j
        · simp [az j hj]
        exact natDegree_mul_le.trans (by have := ad j; omega)
      · unfold b
        split
        · simp
        exact natDegree_mul_le.trans (by rw [natDegree_C]; have := ad (j-1); omega)
    · simp [b, az (n+1) (by omega), ap]
    · intro t z
      have he : (t • u + v + z • p) i = r.eval t + z * p i := by
        simp [r]; exact mul_comm _ _
      dsimp only
      rw [ha, he, mul_add]
      simp only [eval_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ _ (n+1), az (n+1) (by omega), zero_mul, eval_zero,
          zero_mul, add_zero, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [eval_mul]; ring
      · rw [Finset.sum_range_succ' _ (n+1)]
        simp only [b, Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel,
          eval_zero, zero_mul, add_zero, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [eval_mul, eval_C, pow_succ]; ring

-- Reverse the cubic: the derivative at its minimum 0 is the cubic coefficient.
private lemma no_cubic {a b c d : ℝ}
    (h : ∀ z : ℝ, 0 ≤ a + b * z + c * z ^ 2 + d * z ^ 3) : d = 0 := by
  let f (t : ℝ) := a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t
  have hm : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f 0 ≤ f t
    by_cases ht : t = 0
    · exact le_of_eq (by rw [ht])
    have he : f t = (a + b * t⁻¹ + c * t⁻¹ ^ 2 + d * t⁻¹ ^ 3) * t ^ 4 := by
      unfold f; field_simp
    rw [he, show f 0 = 0 by simp [f]]
    exact mul_nonneg (h _) (by positivity)
  have hi := hasDerivAt_id' (0 : ℝ)
  have hd := hm.hasDerivAt_eq_zero (((((hi.fun_pow 4).const_mul a).add
    ((hi.fun_pow 3).const_mul b)).add ((hi.fun_pow 2).const_mul c)).add (hi.const_mul d))
  norm_num at hd
  exact hd

private lemma zero_chart {F : Space → ℝ} (h : Form 4 F) (hn : ∀ x, 0 ≤ F x)
    (u v p : Space) (hp : F p = 0) :
    ∃ a b c : ℝ[X], a.natDegree ≤ 2 ∧ c.natDegree ≤ 4 ∧ ∀ t z : ℝ,
      F (t • u + v + z • p) = a.eval t * z ^ 2 + 2 * b.eval t * z + c.eval t := by
  obtain ⟨a, _, hd, htop, he⟩ := h.chart u v p
  rw [hp, map_zero] at htop
  have hf (t z : ℝ) : F (t • u + v + z • p) = (a 0).eval t + (a 1).eval t * z +
      (a 2).eval t * z ^ 2 + (a 3).eval t * z ^ 3 := by
    rw [he]
    norm_num [Finset.sum_range_succ, htop]
  refine ⟨a 2, C (1 / 2) * a 1, a 0, hd 2, hd 0, fun t z => ?_⟩
  have h3 : (a 3).eval t = 0 := no_cubic (a := (a 0).eval t) (b := (a 1).eval t)
    (c := (a 2).eval t) (fun s => by rw [← hf]; exact hn _)
  rw [hf, h3, eval_mul, eval_C]
  ring

-- Rehomogenize l(t)z + u(t) in the chart t = x/y.
private noncomputable def Q {R : Type} [CommRing R] [Algebra ℝ R]
    (l u : ℝ[X]) (x y z : R) : R :=
  (algebraMap ℝ R (l.coeff 0) * y + algebraMap ℝ R (l.coeff 1) * x) * z +
    (algebraMap ℝ R (u.coeff 0) * y ^ 2 + algebraMap ℝ R (u.coeff 1) * x * y +
      algebraMap ℝ R (u.coeff 2) * x ^ 2)

private noncomputable def fourSq {R : Type} [CommRing R] [Algebra ℝ R]
    (l m u v p q : ℝ[X]) (x y z : R) : R :=
  (Q l u x y z) ^ 2 + (Q m v x y z) ^ 2 + ((Q 0 p x y z) ^ 2 + (Q 0 q x y z) ^ 2)

private lemma Q_eval {l u : ℝ[X]} (hl : l.natDegree ≤ 1) (hu : u.natDegree ≤ 2)
    (x y z : ℝ) (hy : y ≠ 0) :
    Q l u x y z = y ^ 2 * (l.eval (x / y) * (z / y) + u.eval (x / y)) := by
  rw [eval_eq_sum_range' (show l.natDegree < 2 by omega),
      eval_eq_sum_range' (show u.natDegree < 3 by omega)]
  simp [Q, Finset.sum_range_succ]
  field_simp

private lemma extend_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, y ≠ 0 → f y = g y) (y : ℝ) : f y = g y := by
  by_cases hy : y = 0
  · subst y
    have he : f =ᶠ[𝓝[≠] 0] g := Filter.eventually_of_mem self_mem_nhdsWithin h
    exact tendsto_nhds_unique (hf.continuousWithinAt.tendsto.congr' he)
      hg.continuousWithinAt.tendsto
  exact h y hy

private lemma form_squares {F : Space → ℝ} (h : Form 4 F) (hn : ∀ x, 0 ≤ F x)
    (U V W : Space) (hw : F W = 0) :
    ∃ l m u v p q : ℝ[X], ∀ x y z : ℝ,
      F (x • U + y • V + z • W) = fourSq l m u v p q x y z := by
  obtain ⟨a, b, c, ha, hc, he⟩ := zero_chart h hn U V W hw
  obtain ⟨l, m, u, v, p, q, dl, dm, du, dv, dp, dq, hs⟩ :=
    quad_sos (b := b) ha hc (fun t z => by rw [← he]; exact hn _)
  refine ⟨l, m, u, v, p, q, fun x y z => ?_⟩
  apply extend_eq (f := fun r : ℝ => F (x • U + r • V + z • W))
    (g := fun r => fourSq l m u v p q x r z) _ _ _ y
  · exact h.cont.comp (by fun_prop : Continuous fun r : ℝ => x • U + r • V + z • W)
  · unfold fourSq Q; fun_prop
  · intro r hr
    have hrx : x • U + r • V + z • W =
        r • ((x / r) • U + V + (z / r) • W) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr]
    rw [hrx, h.scale, he, hs, fourSq, Q_eval dl du x r z hr, Q_eval dm dv x r z hr,
      Q_eval (l := 0) (by simp) dp x r z hr, Q_eval (l := 0) (by simp) dq x r z hr, eval_zero]
    ring

end Chart

open MvPolynomial

private abbrev Biv := MvPolynomial (Fin 2) ℝ

private lemma homogenize (h : Biv) (hd : h.totalDegree ≤ 4) :
    ∃ F : Space → ℝ, Form 4 F ∧ ∀ t : Fin 2 → ℝ, F ![t 0, t 1, 1] = eval t h := by
  let term (d : Fin 2 →₀ ℕ) (x : Space) :=
    coeff d h * x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ (4 - (d 0 + d 1))
  refine ⟨∑ d ∈ h.support, term d, ?_, fun t => ?_⟩
  · apply Finset.sum_induction _ (Form 4) (fun _ _ => Form.add) (Form.zero 4)
    intro d hmem
    have he := (le_totalDegree hmem).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
    have ht := (((Form.const (coeff d h)).mul_pow 0 (d 0)).mul_pow 1 (d 1)).mul_pow 2
      (4 - (d 0 + d 1))
    rw [zero_add, Nat.add_sub_of_le he] at ht
    exact ht
  · rw [Finset.sum_apply]
    conv_rhs => rw [h.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    change coeff d h * t 0 ^ d 0 * t 1 ^ d 1 * 1 ^ (4 - (d 0 + d 1)) = _
    rw [one_pow, mul_one, mul_assoc]

private lemma nonneg_homogenize {F : Space → ℝ} (h : Form 4 F)
    (hn : ∀ x y : ℝ, 0 ≤ F ![x, y, 1]) (p : Space) : 0 ≤ F p := by
  have hc : Continuous (fun z : ℝ => F ![p 0, p 1, z]) := by
    apply h.cont.comp
    apply continuous_pi
    intro i
    fin_cases i <;> first | exact continuous_const | exact continuous_id
  have hp : ![p 0, p 1, p 2] = p := by funext i; fin_cases i <;> rfl
  suffices 0 ≤ F ![p 0, p 1, p 2] by rwa [hp] at this
  refine extend_nonneg hc 0 ?_ (p 2)
  intro z hz
  have hs : ![p 0, p 1, z] = z • ![p 0 / z, p 1 / z, (1 : ℝ)] := by
    funext i
    fin_cases i
    · exact (mul_div_cancel₀ _ hz).symm
    · exact (mul_div_cancel₀ _ hz).symm
    · exact (mul_one z).symm
  change 0 ≤ F ![p 0, p 1, z]
  rw [hs, h.scale]
  exact mul_nonneg (by positivity) (hn _ _)

private lemma sos_square (p : Biv) : IsSumSq (p ^ 2) := by
  rw [sq]; exact IsSumSq.mul_self p

-- Use the nonzero coordinate i as pivot for a basis ending in the zero W.
private lemma substitute_zero {F : Space → ℝ} (h : Form 4 F) (hn : ∀ x, 0 ≤ F x)
    (W : Space) (hw : F W = 0) (i : Fin 3) (hi : W i ≠ 0) (A : Fin 3 → Biv) :
    ∃ P : Biv, IsSumSq P ∧ ∀ t, F (fun j => eval t (A j)) = eval t P := by
  let U : Space := i.insertNth (α := fun _ => ℝ) 0 ![1, 0]
  let V : Space := i.insertNth (α := fun _ => ℝ) 0 ![0, 1]
  let z := A i * C (W i)⁻¹
  let B (j : Fin 2) := A (i.succAbove j) - z * C (W (i.succAbove j))
  obtain ⟨l, m, u, v, p, q, hs⟩ := form_squares h hn U V W hw
  refine ⟨fourSq l m u v p q (B 0) (B 1) z, ?_, fun t => ?_⟩
  · exact ((sos_square _).add (sos_square _)).add ((sos_square _).add (sos_square _))
  · have he : (fun j => eval t (A j)) =
        eval t (B 0) • U + eval t (B 1) • V + eval t z • W := by
      apply _root_.funext
      rw [Fin.forall_iff_succAbove i]
      constructor
      · simp [U, V, z, mul_assoc, hi]
      · intro j
        fin_cases j <;> simp [U, V, B]
    rw [he, hs]
    simp [fourSq, Q, MvPolynomial.algebraMap_eq]

private lemma substitute {F : Space → ℝ} (h : Form 4 F) (hn : ∀ x, 0 ≤ F x)
    (A : Fin 3 → Biv) :
    ∃ P : Biv, IsSumSq P ∧ ∀ t, F (fun j => eval t (A j)) = eval t P := by
  obtain ⟨W, i, m, G, hi, hm, hg, hgn, hw, he⟩ := reduce_to_zero h hn
  obtain ⟨P, hP, hval⟩ := substitute_zero hg hgn W hw i hi A
  refine ⟨P + (C (Real.sqrt m) * A i ^ 2) ^ 2, hP.add (sos_square _), fun t => ?_⟩
  rw [he, hval, map_add, map_pow, map_mul, eval_C, map_pow, mul_pow, Real.sq_sqrt hm]
  ring

private lemma bivariate_sos (h : Biv) (hd : h.totalDegree ≤ 4)
    (hn : ∀ t, 0 ≤ eval t h) : IsSumSq h := by
  obtain ⟨F, hf, he⟩ := homogenize h hd
  have hf' : ∀ p, 0 ≤ F p := nonneg_homogenize hf (by
    intro x y
    exact (he ![x, y]).symm ▸ hn ![x, y])
  obtain ⟨P, hP, hv⟩ := substitute hf hf' ![X 0, X 1, 1]
  have heq : h = P := by
    apply MvPolynomial.funext
    intro t
    rw [← he, ← hv]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [heq]
  exact hP

end QuarticProof

open MvPolynomial

theorem solution(h : MvPolynomial (Fin 2) ℝ) (hdeg : h.totalDegree ≤ 4) :
    (∀ t : Fin 2 → ℝ, 0 ≤ eval t h) ↔ IsSumSq h := by
  refine ⟨QuarticProof.bivariate_sos h hdeg, ?_⟩
  intro hs t
  clear hdeg
  induction hs with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih
