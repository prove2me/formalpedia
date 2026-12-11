-- Prove2me | solution 1 for HolmesPeres2026.thm11_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:11:51.77742+00:00
-- url     : https://prove2.me/submissions/5a370d3f-717b-43ab-af6b-a36bb09acefb

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026

namespace HPAux_thm11_reduction

theorem binomP_eq_zero_of_lt {m j : ℕ} (h : m < j) (s : ℝ) : binomP m j s = 0 := by
  unfold binomP
  rw [Nat.choose_eq_zero_of_lt h]
  simp

theorem eq43 (m j : ℕ) (s : ℝ) :
    s * deriv (fun s => binomP m j s) s =
      (j : ℝ) * binomP m j s - ((j : ℝ) + 1) * binomP m (j + 1) s := by
  have hd : HasDerivAt (fun s : ℝ => binomP m j s)
      ((m.choose j : ℝ) * ((j : ℝ) * s ^ (j - 1)) * (1 - s) ^ (m - j) +
        (m.choose j : ℝ) * s ^ j * (((m - j : ℕ) : ℝ) * (1 - s) ^ (m - j - 1) * (-1))) s := by
    unfold binomP
    have h1 : HasDerivAt (fun s : ℝ => (m.choose j : ℝ) * s ^ j)
        ((m.choose j : ℝ) * ((j : ℝ) * s ^ (j - 1))) s :=
      (hasDerivAt_pow j s).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h3 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m - j))
        (((m - j : ℕ) : ℝ) * (1 - s) ^ (m - j - 1) * (-1)) s := h2.pow (m - j)
    exact h1.mul h3
  rw [hd.deriv]
  unfold binomP
  have hch : ((j : ℝ) + 1) * (m.choose (j + 1) : ℝ) = (m.choose j : ℝ) * ((m - j : ℕ) : ℝ) := by
    have := Nat.choose_succ_right_eq m j
    have h' : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
      rw [this]
    push_cast at h'
    linarith
  have hpow : s * ((j : ℝ) * s ^ (j - 1)) = (j : ℝ) * s ^ j := by
    cases j with
    | zero => simp
    | succ i =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hsub : m - (j + 1) = m - j - 1 := by omega
  rw [hsub]
  linear_combination (m.choose j : ℝ) * (1 - s) ^ (m - j) * hpow +
    s ^ (j + 1) * (1 - s) ^ (m - j - 1) * hch

theorem binomP_differentiable (m j : ℕ) : Differentiable ℝ (fun s => binomP m j s) := by
  unfold binomP
  fun_prop

theorem prod_update {V : Type*} [Fintype V] [DecidableEq V] (m : V → ℕ) (j : V → ℕ) (v : V)
    (c : ℕ) (s : ℝ) :
    ∏ w, binomP (m w) (Function.update j v c w) s =
      binomP (m v) c s * ∏ w ∈ Finset.univ.erase v, binomP (m w) (j w) s := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

theorem hasDerivAt_prod {V : Type*} [Fintype V] [DecidableEq V] (m j : V → ℕ) (s : ℝ) :
    HasDerivAt (fun s => ∏ w, binomP (m w) (j w) s)
      (∑ v, (∏ w ∈ Finset.univ.erase v, binomP (m w) (j w) s) *
        deriv (fun s => binomP (m v) (j v) s) s) s := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun w s => binomP (m w) (j w) s)
    (f' := fun w => deriv (fun s => binomP (m w) (j w) s) s) (x := s)
    (fun w _ => (binomP_differentiable (m w) (j w) s).hasDerivAt)
  simpa [smul_eq_mul] using h

theorem shift {V : Type*} [Fintype V] [DecidableEq V] (f : (V → ℕ) → ℝ) (m : V → ℕ) (s : ℝ)
    (v : V) :
    ∑ j ∈ Fintype.piFinset (fun v => Finset.range (m v + 1)),
        ((j v : ℝ) + 1) * f (fun w => j w + 1) *
          ∏ w, binomP (m w) (Function.update j v (j v + 1) w) s =
      ∑ j ∈ Fintype.piFinset (fun v => Finset.range (m v + 1)),
        (j v : ℝ) * f (Function.update (fun w => j w + 1) v (j v)) *
          ∏ w, binomP (m w) (j w) s := by
  have hkey : ∀ j : V → ℕ, ((j v : ℝ) + 1) * f (fun w => j w + 1) *
        ∏ w, binomP (m w) (Function.update j v (j v + 1) w) s =
      ((Function.update j v (j v + 1)) v : ℝ) *
        f (Function.update (fun w => (Function.update j v (j v + 1)) w + 1) v
          ((Function.update j v (j v + 1)) v)) *
        ∏ w, binomP (m w) ((Function.update j v (j v + 1)) w) s := by
    intro j
    have e1 : Function.update (fun w => (Function.update j v (j v + 1)) w + 1) v
        ((Function.update j v (j v + 1)) v) = fun w => j w + 1 := by
      funext w
      by_cases hw : w = v
      · subst hw
        simp
      · simp [Function.update_of_ne hw]
    rw [e1, Function.update_self]
    push_cast
    ring
  refine Finset.sum_bij_ne_zero (fun j _ _ => Function.update j v (j v + 1)) ?_ ?_ ?_ ?_
  · intro j hj hne
    rw [Fintype.mem_piFinset] at hj ⊢
    intro w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Finset.mem_range]
      by_contra hlt
      apply hne
      have hz : binomP (m w) (j w + 1) s = 0 := binomP_eq_zero_of_lt (by omega) s
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [Function.update_self]; exact hz),
        mul_zero]
    · rw [Function.update_of_ne hw]
      exact hj w
  · intro j1 _ _ j2 _ _ h
    funext w
    by_cases hw : w = v
    · subst hw
      have := congrFun h w
      rw [Function.update_self, Function.update_self] at this
      omega
    · have := congrFun h w
      rwa [Function.update_of_ne hw, Function.update_of_ne hw] at this
  · intro b hb hne
    have hbv : b v ≠ 0 := by
      intro h0
      apply hne
      rw [h0]
      simp
    have hupd : Function.update (Function.update b v (b v - 1)) v
        ((Function.update b v (b v - 1)) v + 1) = b := by
      rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel (by omega)]
      exact Function.update_eq_self v b
    refine ⟨Function.update b v (b v - 1), ?_, ?_, hupd⟩
    · rw [Fintype.mem_piFinset] at hb ⊢
      intro w
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self, Finset.mem_range]
        have := Finset.mem_range.mp (hb w)
        omega
      · rw [Function.update_of_ne hw]
        exact hb w
    · rw [hkey, hupd]
      exact hne
  · intro j _ _
    exact hkey j

theorem lemma41a_aux {V : Type*} [Fintype V] [DecidableEq V] (f : (V → ℕ) → ℝ) (m : V → ℕ)
    (s : ℝ) :
    HasDerivAt (binomMix f m)
      (∑ j ∈ Fintype.piFinset (fun v => Finset.range (m v + 1)),
        f (fun v => j v + 1) * ∑ v, (∏ w ∈ Finset.univ.erase v, binomP (m w) (j w) s) *
          deriv (fun s => binomP (m v) (j v) s) s) s := by
  unfold binomMix
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_prod m j s).const_mul _

theorem lemma41a' {V : Type*} [Fintype V] [DecidableEq V] (f : (V → ℕ) → ℝ) (m : V → ℕ)
    (s : ℝ) :
    s * deriv (binomMix f m) s =
      ∑ j ∈ Fintype.piFinset (fun v => Finset.range (m v + 1)),
        (∑ v, (j v : ℝ) * deltaV f (fun w => j w + 1) v) * ∏ v, binomP (m v) (j v) s := by
  rw [(lemma41a_aux f m s).deriv, Finset.mul_sum]
  have hterm : ∀ j : V → ℕ,
      s * (f (fun v => j v + 1) * ∑ v, (∏ w ∈ Finset.univ.erase v, binomP (m w) (j w) s) *
        deriv (fun s => binomP (m v) (j v) s) s) =
      ∑ v, ((j v : ℝ) * f (fun w => j w + 1) * ∏ w, binomP (m w) (j w) s -
        ((j v : ℝ) + 1) * f (fun w => j w + 1) *
          ∏ w, binomP (m w) (Function.update j v (j v + 1) w) s) := by
    intro j
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [prod_update, ← Finset.mul_prod_erase Finset.univ (fun w => binomP (m w) (j w) s)
      (Finset.mem_univ v)]
    have h := eq43 (m v) (j v) s
    linear_combination (f (fun v => j v + 1) *
      ∏ w ∈ Finset.univ.erase v, binomP (m w) (j w) s) * h
  have hrhs : ∀ j : V → ℕ,
      (∑ v, (j v : ℝ) * deltaV f (fun w => j w + 1) v) * ∏ v, binomP (m v) (j v) s =
      ∑ v, ((j v : ℝ) * f (fun w => j w + 1) * ∏ w, binomP (m w) (j w) s -
        (j v : ℝ) * f (Function.update (fun w => j w + 1) v (j v)) *
          ∏ w, binomP (m w) (j w) s) := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold deltaV
    by_cases h0 : j v = 0
    · simp [h0]
    · have h2 : 2 ≤ j v + 1 := by omega
      rw [if_pos h2, Nat.add_sub_cancel]
      ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_congr rfl (fun j _ => hrhs j),
    Finset.sum_comm, Finset.sum_comm (s := Fintype.piFinset (fun v => Finset.range (m v + 1)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, shift f m s v]

theorem binomP_nonneg (m j : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ binomP m j q := by
  unfold binomP
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
    (pow_nonneg (sub_nonneg.mpr hq1) _)

theorem thm11_analytic' {V : Type*} [Fintype V] [DecidableEq V] (f : (V → ℕ) → ℝ) (m : V → ℕ)
    (hg : ∀ k : V → ℕ, (∀ v, 1 ≤ k v) → ∑ v, ((k v : ℝ) - 1) * deltaV f k v ≤ f k)
    (h1 : 0 < f (fun _ => 1)) :
    StrictAntiOn (fun q => binomMix f m q / q) (Set.Ioc 0 1) := by
  have hdiff : ∀ q, HasDerivAt (binomMix f m) (deriv (binomMix f m) q) q :=
    fun q => (lemma41a_aux f m q).differentiableAt.hasDerivAt
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · intro q hq
    have hq0 : q ≠ 0 := ne_of_gt hq.1
    exact ((hdiff q).continuousAt.div continuousAt_id hq0).continuousWithinAt
  · intro q hq
    rw [interior_Ioc] at hq
    have hq0 : q ≠ 0 := ne_of_gt hq.1
    have hd := (hdiff q).div (hasDerivAt_id q) hq0
    have hd' : deriv (fun q => binomMix f m q / q) q =
        (deriv (binomMix f m) q * q - binomMix f m q * 1) / q ^ 2 := hd.deriv
    rw [hd']
    have hkey : q * deriv (binomMix f m) q < binomMix f m q := by
      rw [lemma41a']
      unfold binomMix
      apply Finset.sum_lt_sum
      · intro j _
        apply mul_le_mul_of_nonneg_right _
          (Finset.prod_nonneg fun v _ => binomP_nonneg _ _ hq.1.le hq.2.le)
        have h := hg (fun w => j w + 1) (fun v => by omega)
        simpa using h
      · refine ⟨fun _ => 0, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro v
          simp
        · apply mul_lt_mul_of_pos_right _ (Finset.prod_pos fun v _ => ?_)
          · simpa using h1
          · unfold binomP
            have : 0 < 1 - q := by linarith [hq.2]
            simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
              Nat.sub_zero]
            positivity
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith


end HPAux_thm11_reduction

open HPAux_thm11_reduction

theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (P : V → V → ℝ) (L : V → ℕ)
    (hprop : ∀ x, ∀ q ∈ Set.Ioc (0 : ℝ) 1,
      q * expCover (lazy P q) x L = binomMix (fun k => expCover P x k) (fun v => L v - 1) q)
    (hlem : ∀ x (k : V → ℕ), (∀ v, 1 ≤ k v) →
      ∑ v, ((k v : ℝ) - 1) * deltaV (expCover P x) k v ≤ expCover P x k)
    (hpos : ∀ x, 0 < expCover P x (fun _ => 1)) :
    (∀ x, StrictAntiOn (fun q => expCover (lazy P q) x L) (Set.Ioc 0 1)) ∧
      StrictAntiOn (fun q => ⨆ x, expCover (lazy P q) x L) (Set.Ioc 0 1) := by
  have heq : ∀ x, ∀ q ∈ Set.Ioc (0 : ℝ) 1, expCover (lazy P q) x L =
      binomMix (fun k => expCover P x k) (fun v => L v - 1) q / q := by
    intro x q hq
    have hq0 : q ≠ 0 := ne_of_gt hq.1
    rw [eq_div_iff hq0, mul_comm]
    exact hprop x q hq
  have hx : ∀ x, StrictAntiOn (fun q => expCover (lazy P q) x L) (Set.Ioc 0 1) := by
    intro x q1 hq1 q2 hq2 hlt
    have ha := thm11_analytic' (fun k => expCover P x k) (fun v => L v - 1) (hlem x) (hpos x)
    have := ha hq1 hq2 hlt
    simp only at this ⊢
    rw [heq x q1 hq1, heq x q2 hq2]
    exact this
  refine ⟨hx, ?_⟩
  intro q1 hq1 q2 hq2 hlt
  simp only
  obtain ⟨x, hxsup⟩ := exists_eq_ciSup_of_finite (f := fun x => expCover (lazy P q2) x L)
  rw [← hxsup]
  exact lt_of_lt_of_le (hx x hq1 hq2 hlt)
    (le_ciSup (f := fun x => expCover (lazy P q1) x L) (Set.finite_range _).bddAbove x)
