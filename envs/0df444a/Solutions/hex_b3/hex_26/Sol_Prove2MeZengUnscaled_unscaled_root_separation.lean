-- Prove2me | solution 1 for Prove2MeZengUnscaled.unscaled_root_separation
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-19T06:50:15.570902+00:00
-- url     : https://prove2.me/submissions/729924d6-a68b-43d5-bcc0-9b10e9fd64a3

import Definitions.hex_44.hex_3e.Def_Prove2MeZengUnscaled

/-!
Strict separation for the original rows in Zeng, arXiv:2610.28691v2, §13.
We use the dilation argument of the Solved Conjectures proof, with a finite
parameter-shift induction to obtain strict separation within each row.
-/

open Prove2MeZengUnscaled Polynomial Finset Filter Topology

namespace RowSeparation
noncomputable section

variable {q c : ℝ} {n i j : ℕ} {p : ℝ[X]} {r : ℕ → ℝ}

/-- The first n entries of r list the root magnitudes, in increasing order. -/
private structure Sep (q : ℝ) (n : ℕ) (p : ℝ[X]) (r : ℕ → ℝ) : Prop where
  deg : p.natDegree = n
  lead : 0 < p.leadingCoeff
  pos : ∀ i < n, 0 < r i
  root : ∀ i < n, p.eval (-r i) = 0
  gap : ∀ i j, i < j → j < n → r i < q * r j

private lemma Sep.lt (h : Sep q n p r) (hq : q < 1) (hij : i < j) (hj : j < n) :
    r i < r j :=
  (h.gap i j hij hj).trans (mul_lt_of_lt_one_left (h.pos j hj) hq)

private lemma Sep.factor (h : Sep q n p r) (hq : q < 1) :
    p = C p.leadingCoeff * ∏ j ∈ range n, (X + C (r j)) := by
  let f (i : ℕ) := -r i
  have dv : (∏ i ∈ range n, (X - C (f i))) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hne
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply isUnit_iff_ne_zero.mpr
      refine sub_ne_zero.mpr (fun e => ?_)
      have he : r a = r b := neg_injective e
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact (h.lt hq hab (mem_range.mp hb)).ne he
      · exact (h.lt hq hba (mem_range.mp ha)).ne he.symm
    · exact fun a ha => dvd_iff_isRoot.mpr (h.root a (mem_range.mp ha))
  have eq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C f _)
    dv (by rw [h.deg, natDegree_finsetProd_X_sub_C_eq_card, card_range])
  simpa [f, sub_eq_add_neg] using eq

private lemma Sep.sign (h : Sep q n p r) (hq : q < 1) (hi : i ≤ n) {x : ℝ}
    (l : ∀ j < i, r j < x) (u : ∀ j, i ≤ j → j < n → x < r j) :
    0 < (-1 : ℝ)^i * p.eval (-x) := by
  have he : p.eval (-x) = p.leadingCoeff * ∏ j ∈ range n, (-x + r j) := by
    conv_lhs => rw [h.factor hq]
    simp [eval_prod]
  rw [he, ← prod_range_mul_prod_Ico (fun j => -x + r j) hi,
    mul_left_comm, ← mul_assoc ((-1 : ℝ)^i)]
  apply mul_pos h.lead
  apply mul_pos
  · have eq : (-1 : ℝ)^i = ∏ _j ∈ range i, (-1 : ℝ) := by simp
    rw [eq, ← prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    linarith [l j (mem_range.mp hj)]
  · apply Finset.prod_pos
    intro j hj
    linarith [u j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]

private lemma Sep.before (h : Sep q n p r) (hq : q < 1) (hi : i < n) :
    0 < (-1 : ℝ)^i * p.eval (-(q * r i)) := by
  apply h.sign hq hi.le (fun j hj => h.gap j i hj hi)
  intro j hij hj
  refine lt_of_lt_of_le (mul_lt_of_lt_one_left (h.pos i hi) hq) ?_
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (h.lt hq hij hj).le

private lemma Sep.after (h : Sep q n p r) (hq : q < 1) (hq0 : 0 < q) (hi : i < n) :
    0 < (-1 : ℝ)^(i+1) * p.eval (-(r i/q)) := by
  apply h.sign hq hi
  · intro j hj
    have le : r j ≤ r i := by
      rcases (show j ≤ i by omega).eq_or_lt with rfl | e
      · exact le_rfl
      · exact (h.lt hq e hi).le
    exact le.trans_lt ((lt_div_iff₀ hq0).mpr (mul_lt_of_lt_one_right (h.pos i hi) hq))
  · intro j hj hjn
    exact (div_lt_iff₀ hq0).mpr (by rw [mul_comm]; exact h.gap i j hj hjn)

private lemma eventually_sign (hd : p.natDegree = n) (hp : 0 < p.leadingCoeff)
    (a : ℝ) : ∃ x : ℝ, a < x ∧ 0 < (-1 : ℝ)^n * p.eval (-x) := by
  have h := (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ => (-1 : ℝ)^n) (l := atBot)).mul
    p.isEquivalent_atBot_lead
  have ev := h.eventually_pos (by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp only [Pi.mul_apply, hd]
    rw [mul_left_comm, ← mul_pow]
    exact mul_pos hp (pow_pos (by linarith) _))
  obtain ⟨y, hy, hy'⟩ := (ev.and (eventually_lt_atBot (-a))).exists
  exact ⟨-y, by linarith, by simpa using hy⟩

private lemma bracket (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : 0 < (-1 : ℝ)^i * p.eval (-a)) (hb : 0 < (-1 : ℝ)^(i+1) * p.eval (-b)) :
    ∃ x, a < x ∧ x < b ∧ p.eval (-x) = 0 := by
  let f := fun t => (-1 : ℝ)^i * p.eval (-t)
  have hc : Continuous f := continuous_const.mul (p.continuous.comp continuous_neg)
  have hn : f b < 0 := by
    unfold f
    rw [pow_succ] at hb
    linarith
  obtain ⟨x, ⟨h1, h2⟩, e⟩ := intermediate_value_Ioo' hab.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f b) (f a) from ⟨hn, ha⟩)
  exact ⟨x, h1, h2, (mul_eq_zero.mp e).resolve_left (by positivity)⟩

/-- The order on the magnitudes removes any dependence on the choice of roots. -/
private lemma Sep.unique (h : Sep q n p r) (hq : q < 1) {s : ℕ → ℝ}
    (hs : ∀ i j, i < j → j < n → s i < s j)
    (hz : ∀ i < n, p.eval (-s i) = 0) (i : ℕ) (hi : i < n) : s i = r i := by
  let f (i : Fin n) := s i
  let g (i : Fin n) := r i
  have hf : StrictMono f := fun a b e => hs a b e b.isLt
  have hg : StrictMono g := fun _ b e => h.lt hq e b.isLt
  have sub : Set.range f ⊆ Set.range g := by
    rintro _ ⟨j, rfl⟩
    have e := hz j j.isLt
    rw [h.factor hq, eval_mul, eval_C, eval_prod] at e
    obtain ⟨k, hk, ek⟩ := Finset.prod_eq_zero_iff.mp
      ((mul_eq_zero.mp e).resolve_left h.lead.ne')
    simp only [eval_add, eval_X, eval_C] at ek
    exact ⟨⟨k, mem_range.mp hk⟩, (neg_add_eq_zero.mp ek).symm⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_range_of_injective hg.injective, Set.ncard_range_of_injective hf.injective]) (Set.finite_range g)
  exact congrFun (hf.range_inj hg |>.mp eq) ⟨i, hi⟩

/-- A new root in each gap, with one on each exterior side. -/
private lemma grow {P : ℝ[X]} (h : Sep q n p r) (hq : q < 1) (hq0 : 0 < q)
    (hd : P.natDegree = n+1) (hp : 0 < P.leadingCoeff) (h0 : 0 < P.eval 0)
    (hr : ∀ i < n, 0 < (-1 : ℝ)^(i+1) * P.eval (-r i))
    (hl : ∀ i < n, 0 < (-1 : ℝ)^(i+1) * P.eval (-(r i/q))) :
    ∃ s, Sep q (n+1) P s := by
  let L (i : ℕ) := if i = 0 then 0 else r (i-1)/q
  have left (i) (hi : i < n+1) : 0 ≤ L i ∧ 0 < (-1 : ℝ)^i * P.eval (-(L i)) := by
    cases i with
    | zero => simpa [L] using h0
    | succ i =>
      have hin : i < n := by omega
      simpa [L] using And.intro (div_nonneg (h.pos i hin).le hq0.le) (hl i hin)
  have ex (i) (hi : i < n+1) :
      ∃ x, L i < x ∧ (i < n → x < r i) ∧ P.eval (-x) = 0 := by
    by_cases hn : i < n
    · have hlt : L i < r i := by
        cases i with
        | zero => exact h.pos 0 hn
        | succ i =>
          simp only [L, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          rw [div_lt_iff₀ hq0, mul_comm]
          exact h.gap i (i+1) (by omega) hn
      obtain ⟨x, h1, h2, h3⟩ := bracket P hlt (left i hi).2 (hr i hn)
      exact ⟨x, h1, fun _ => h2, h3⟩
    · have : i = n := by omega
      subst i
      obtain ⟨b, hb, hb'⟩ := eventually_sign hd hp (L n)
      obtain ⟨x, h1, _, h3⟩ := bracket P hb (left n hi).2 hb'
      exact ⟨x, h1, fun h' => (hn h').elim, h3⟩
  choose! s h1 h2 h3 using ex
  refine ⟨s, hd, hp, fun i hi => (left i hi).1.trans_lt (h1 i hi), h3, ?_⟩
  intro i j hij hj
  have bound : r (j-1)/q < s j := by simpa [L, show j ≠ 0 by omega] using h1 j hj
  have last := (div_lt_iff₀ hq0).mp bound
  rw [mul_comm] at last
  refine (h2 i (by omega) (by omega)).trans_le (le_trans ?_ last.le)
  rcases (show i ≤ j-1 by omega).eq_or_lt with e | e
  · rw [e]
  · exact (h.lt hq e (by omega)).le

/-- The outward dilation operator. The top coefficient may cancel, in which
case there is no need to find a root beyond the last old one. -/
private lemma outward {P : ℝ[X]} {d : ℕ} (h : Sep q n p r) (hq : q < 1) (hq0 : 0 < q)
    (hd : P.natDegree = d) (hp : 0 < P.leadingCoeff) (hdn : d ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ x : ℝ, b * P.eval (-x) = p.eval (-x) - a * p.eval (-(x/q))) :
    ∃ s, Sep q d P s ∧ ∀ i < d, r i < s i := by
  have left (i) (hi : i < d) : 0 < (-1 : ℝ)^i * P.eval (-r i) := by
    have hi' := hi.trans_le hdn
    have sign := h.after hq hq0 hi'
    rw [pow_succ] at sign
    apply pos_of_mul_pos_right _ hb.le
    rw [mul_left_comm, he, h.root i hi']
    linarith [mul_pos ha sign]
  have right (i) (hi : i < n) : 0 < (-1 : ℝ)^i * P.eval (-(q * r i)) := by
    apply pos_of_mul_pos_right _ hb.le
    rw [mul_left_comm, he, mul_div_cancel_left₀ _ hq0.ne', h.root i hi, mul_zero, sub_zero]
    exact h.before hq hi
  have ex (i) (hi : i < d) :
      ∃ x, r i < x ∧ (i+1 < n → x < q*r (i+1)) ∧ P.eval (-x) = 0 := by
    by_cases hj : i+1 < n
    · obtain ⟨x, h1, h2, hz⟩ :=
        bracket P (h.gap i (i+1) (by omega) hj) (left i hi) (right (i+1) hj)
      exact ⟨x, h1, fun _ => h2, hz⟩
    · obtain ⟨b', h1, h2⟩ := eventually_sign hd hp (r i)
      rw [show d = i+1 by omega] at h2
      obtain ⟨x, h1, _, hz⟩ := bracket P h1 (left i hi) h2
      exact ⟨x, h1, fun hh => (hj hh).elim, hz⟩
  choose! s h1 h2 hz using ex
  refine ⟨s, ⟨hd, hp, fun i hi => (h.pos i (hi.trans_le hdn)).trans (h1 i hi), hz, ?_⟩, h1⟩
  intro i j hij hj
  refine (h2 i (by omega) (by omega)).trans (mul_lt_mul_of_pos_left ?_ hq0)
  rcases (show i+1 ≤ j by omega).eq_or_lt with e | e
  · rw [e]; exact h1 j hj
  · exact (h.lt hq e (by omega)).trans (h1 j hj)

/-! Coefficients and the two parameter shifts. -/

private def wt (q c : ℝ) (n k : ℕ) :=
  q^(k*(k-1))*b q c n / (b q c k * b q c (n-k))

private def poly (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ range (n+1), monomial k (f k)

private lemma poly_eval (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (poly n f).eval x = ∑ k ∈ range (n+1), f k * x^k := by
  simp only [poly, eval_finsetSum, eval_monomial]

private lemma poly_deg {f : ℕ → ℝ} (hf : 0 < f n) :
    (poly n f).natDegree = n ∧ 0 < (poly n f).leadingCoeff := by
  have hc (i : ℕ) : (poly n f).coeff i = if i ≤ n then f i else 0 := by
    simp [poly, finsetSum_coeff, coeff_monomial]
  have hle : (poly n f).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [hc, if_neg (not_le.mpr hN)]
  have he : (poly n f).coeff n = f n := by rw [hc, if_pos le_rfl]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hle (he.symm ▸ hf.ne')
  exact ⟨hd, by rw [leadingCoeff, hd, he]; exact hf⟩

private lemma poch_pos (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n : ℕ) : 0 < qPochhammer c q n := by
  apply prod_pos
  intro i _
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hc0.le
    (pow_le_one₀ hq0.le hq.le)) hc)

private lemma bpos (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n : ℕ) : 0 < b q c n :=
  mul_pos (poch_pos hq0 hq hq0 hq n) (poch_pos hq0 hq hc0 hc n)

private lemma wpos (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n k : ℕ) : 0 < wt q c n k :=
  div_pos (mul_pos (pow_pos hq0 _) (bpos hq0 hq hc0 hc _))
    (mul_pos (bpos hq0 hq hc0 hc _) (bpos hq0 hq hc0 hc _))

private lemma row_eval (q c : ℝ) (n : ℕ) (x : ℝ) :
    (row q c n).eval x = ∑ k ∈ range (n+1), wt q c n k * x^k :=
  poly_eval n (wt q c n) x

private lemma row_deg (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1) (n : ℕ) :
    (row q c n).natDegree = n ∧ 0 < (row q c n).leadingCoeff :=
  poly_deg (f := wt q c n) (wpos hq0 hq hc0 hc n n)

private lemma bs (q c : ℝ) (i : ℕ) :
    b q c (i+1) = b q c i * (1-q^(i+1)) * (1-c*q^i) := by
  simp only [b, qPochhammer, prod_range_succ, pow_succ]
  ring

private lemma bs' (q c : ℝ) (i : ℕ) :
    b q c (i+1) = (1-c)*(1-q^(i+1))*b q (c*q) i := by
  unfold b qPochhammer
  rw [prod_range_succ, prod_range_succ' (fun j => 1-c*q^j)]
  simp only [pow_succ']
  simp_rw [← mul_assoc c q]
  ring

private lemma shift_b (q c : ℝ) (i : ℕ) :
    (1-c)*b q (c*q) i = (1-c*q^i)*b q c i := by
  have e : (1-c)*qPochhammer (c*q) q i = (1-c*q^i)*qPochhammer c q i := by
    have e1 := prod_range_succ (fun j => 1-c*q^j) i
    rw [prod_range_succ'] at e1
    simp only [pow_succ', pow_zero, mul_one, ← mul_assoc c q] at e1
    unfold qPochhammer
    rw [mul_comm, e1, mul_comm]
  unfold b
  rw [mul_left_comm, e, mul_left_comm (1-c*q^i)]

private lemma shift_left (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n k : ℕ) (hk : k ≤ n) :
    (1-c) * (1-q^(n+1-k)) * wt q c (n+1) k =
      (1-q^(n+1)) * (1-c*q^k) * wt q (c*q) n k := by
  have B := bpos hq0 hq hc0 hc
  have B' := bpos hq0 hq (mul_pos hc0 hq0) ((mul_lt_of_lt_one_right hc0 hq).trans hc)
  unfold wt
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (mul_pos (B _) (B _)).ne' (mul_pos (B' _) (B' _)).ne',
    show n+1-k = n-k+1 by omega, bs' q c n, bs' q c (n-k)]
  linear_combination
    q^(k*(k-1)) * (1-c) * (1-q^(n-k+1)) * (1-q^(n+1)) *
      b q (c*q) n * b q (c*q) (n-k) * shift_b q c k

private lemma shift_right (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n k : ℕ) (hk : k ≤ n) :
    (1-c) * q^(n-k) * (1-q^(k+1)) * wt q c (n+1) (k+1) =
      (1-q^(n+1)) * (q^n*q^k-c*q^(2*n)) * wt q (c*q) n k := by
  have B := bpos hq0 hq hc0 hc
  have B' := bpos hq0 hq (mul_pos hc0 hq0) ((mul_lt_of_lt_one_right hc0 hq).trans hc)
  have e : q^(n-k) * q^k = q^n := by rw [← pow_add, Nat.sub_add_cancel hk]
  have e' : q^n*q^k-c*q^(2*n) = q^(n-k)*q^(2*k)*(1-c*q^(n-k)) := by
    rw [pow_mul', pow_mul', ← e]; ring
  unfold wt
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (mul_pos (B _) (B _)).ne' (mul_pos (B' _) (B' _)).ne',
    Nat.add_sub_add_right n 1 k, bs' q c n, bs' q c k, e',
    show (k+1)*(k+1-1) = k*(k-1)+2*k by
      rw [Nat.add_sub_cancel, Nat.mul_sub, mul_one]
      rw [Nat.add_mul, one_mul]
      have := Nat.le_mul_self k
      omega, pow_add]
  linear_combination
    q^(k*(k-1)) * q^(2*k) * q^(n-k) * (1-c) * (1-q^(k+1)) * (1-q^(n+1)) *
      b q (c*q) n * b q (c*q) k * shift_b q c (n-k)

/-- A finite parameter shift. At a positive root magnitude of the shifted row
only the second term survives, and after division by q only the first survives. -/
private lemma recurrence (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n : ℕ) (x : ℝ) :
    (1-c) * (row q c (n+1)).eval x =
      (1-c*q^(2*n)*x) * (row q (c*q) n).eval x +
      (q^n*x-c) * (row q (c*q) n).eval (q*x) := by
  let f (k : ℕ) := (1-c) * (1-q^(n+1-k)) * wt q c (n+1) k * x^k
  let g (k : ℕ) := (1-c) * q^(n+1-k) * (1-q^k) * wt q c (n+1) k * x^k
  have he : (1-q^(n+1)) * ((1-c) * (row q c (n+1)).eval x) =
      (∑ k ∈ range (n+1), f k) + ∑ k ∈ range (n+1), g (k+1) := by
    have h1 : (∑ k ∈ range (n+1+1), f k) = ∑ k ∈ range (n+1), f k := by
      rw [sum_range_succ]; simp [f]
    have h2 : (∑ k ∈ range (n+1+1), g k) = ∑ k ∈ range (n+1), g (k+1) := by
      rw [sum_range_succ']; simp [g]
    rw [← h1, ← h2, ← sum_add_distrib, row_eval, mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkk : n+1-k+k = n+1 := Nat.sub_add_cancel (by simpa using hk)
    have e : q^(n+1-k)*q^k = q^(n+1) := by rw [← pow_add, hkk]
    dsimp only [f,g]
    linear_combination (1-c)*wt q c (n+1) k * x^k * e
  apply mul_left_cancel₀ (sub_pos.mpr (pow_lt_one₀ hq0.le hq (by omega : n+1 ≠ 0))).ne'
  rw [he, row_eval, row_eval, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa using hk
  dsimp only [f, g]
  rw [Nat.add_sub_add_right n 1 k, shift_left hq0 hq hc0 hc n k hkn,
    shift_right hq0 hq hc0 hc n k hkn, mul_pow, pow_succ x k]
  ring

private lemma all_rows (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n : ℕ) : ∃ r, Sep q n (row q c n) r := by
  induction n generalizing c with
  | zero =>
    obtain ⟨hd,hp⟩ := row_deg hq0 hq hc0 hc 0
    exact ⟨fun _ => 0, hd, hp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih (mul_pos hc0 hq0) ((mul_lt_of_lt_one_right hc0 hq).trans hc)
    obtain ⟨hd, hp⟩ := row_deg hq0 hq hc0 hc (n+1)
    refine grow hr hq hq0 hd hp ?_ ?_ ?_
    · have h := wpos hq0 hq hc0 hc (n+1) 0
      rw [row_eval, sum_eq_single_of_mem 0 (by simp)]
      · simpa using h
      · intro k _ hne
        rw [zero_pow hne, mul_zero]
    · intro i hi
      have hi' := hr.before hq hi
      have hx := hr.pos i hi
      have hpos : 0 < q^n * r i + c := by positivity
      apply pos_of_mul_pos_right _ (sub_nonneg.mpr hc.le)
      rw [mul_left_comm, recurrence hq0 hq hc0 hc n, hr.root i hi, mul_zero, zero_add,
        mul_neg, mul_neg q, pow_succ]
      linarith [mul_pos hpos hi']
    · intro i hi
      have hi' := hr.after hq hq0 hi
      have hx := hr.pos i hi
      have hpos : 0 < 1+c*q^(2*n)*(r i/q) := by positivity
      apply pos_of_mul_pos_right _ (sub_nonneg.mpr hc.le)
      rw [mul_left_comm, recurrence hq0 hq hc0 hc n, mul_neg q,
        mul_div_cancel₀ _ hq0.ne', hr.root i hi, mul_zero, add_zero]
      linarith [mul_pos hpos hi']

/-! Compare two consecutive rows at the same parameter c by applying
two operators of the form p(t) - a p(t/q). -/

private def mid (q c : ℝ) (n k : ℕ) := (1-q^(n+1-k)) * wt q c (n+1) k

private lemma dilate (hq0 : 0 < q) (f : ℕ → ℝ) (n : ℕ) (u t : ℝ) :
    (poly n f).eval t - u*q^n * (poly n f).eval (t/q) =
    ∑ k ∈ range (n+1), (1-u*q^(n-k)) * f k * t^k := by
  rw [poly_eval, poly_eval, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h : q^(n-k) * q^k = q^n := by
    rw [← pow_add, Nat.sub_add_cancel (by simpa using hk)]
  rw [div_pow, ← h]
  field_simp

private lemma drop_top (hq0 : 0 < q) (c : ℝ) (n : ℕ) (x : ℝ) :
    1 * (poly n (mid q c n)).eval (-x) =
      (row q c (n+1)).eval (-x) - q^(n+1) * (row q c (n+1)).eval (-(x/q)) := by
  have he := dilate hq0 (wt q c (n+1)) (n+1) 1 (-x)
  rw [one_mul, neg_div, sum_range_succ] at he
  rw [one_mul, poly_eval]
  change _ = (poly (n+1) (wt q c (n+1))).eval _ -
    _ * (poly (n+1) (wt q c (n+1))).eval _
  rw [he]
  simp only [Nat.sub_self, pow_zero, one_mul, sub_self, zero_mul, add_zero, mid]

private lemma shrink (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    (n : ℕ) (x : ℝ) :
    ((1-q^(n+1))*(1-c*q^n)) * (row q c n).eval (-x) =
      (poly n (mid q c n)).eval (-x) - c*q^n * (poly n (mid q c n)).eval (-(x/q)) := by
  rw [← neg_div, dilate hq0, row_eval, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa using hk
  have B := bpos hq0 hq hc0 hc
  rw [← mul_assoc, mid, ← mul_assoc (1-c*_), wt, wt,
    ← mul_div_assoc, ← mul_div_assoc, show n+1-k = n-k+1 by omega]
  congr 1
  apply (div_eq_div_iff (mul_pos (B _) (B _)).ne' (mul_pos (B _) (B _)).ne').mpr
  rw [bs q c n, bs q c (n-k)]
  ring

private lemma move_out (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    {s : ℕ → ℝ} (h : Sep q n (row q c n) r)
    (hs : Sep q (n+1) (row q c (n+1)) s) (i : ℕ) (hi : i < n) :
    s i < r i := by
  have he : 0 < mid q c n n := by
    simpa [mid] using mul_pos (sub_pos.mpr hq) (wpos hq0 hq hc0 hc (n+1) n)
  obtain ⟨hd, hp⟩ := poly_deg (f := mid q c n) he
  obtain ⟨u, hu, hsu⟩ := outward hs hq hq0 hd hp (by omega)
    (pow_pos hq0 (n+1)) one_pos (drop_top hq0 c n)
  have hc' : c*q^n < 1 := (mul_le_of_le_one_right hc0.le (pow_le_one₀ hq0.le hq.le)).trans_lt hc
  have hk : q^(n+1) < 1 := pow_lt_one₀ hq0.le hq (by omega)
  obtain ⟨v, hv, huv⟩ := outward hu hq hq0 h.deg h.lead le_rfl
    (mul_pos hc0 (pow_pos hq0 n)) (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hc'))
    (shrink hq0 hq hc0 hc n)
  rw [← h.unique hq (s := v) (fun _ _ => hv.lt hq) hv.root i hi]
  exact (hsu i hi).trans (huv i hi)

/-! Reversing the row gives the bound on the other side. -/

private lemma exponent (n k : ℕ) (hk : k ≤ n) :
    n*(n-1) + k*(k-1) = (2*(n-1))*k + (n-k)*(n-k-1) := by
  have E (j : ℕ) : j*(j-1) + j = j*j := by
    rw [Nat.mul_sub, mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have he : n*n + k*k = 2*n*k + (n-k)*(n-k) := by
    nth_rw 1 2 3 [← Nat.sub_add_cancel hk]
    ring
  have hf : 2*(n-1)*k + 2*k = 2*n*k := by
    rcases n with _ | n
    · simp [Nat.eq_zero_of_le_zero hk]
    · rw [Nat.add_sub_cancel]; ring
  have := E n
  have := E k
  have := E (n-k)
  omega

private lemma reciprocal (hq0 : 0 < q) (c : ℝ) (n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    q^(n*(n-1)) * t^n * (row q c n).eval (1/(q^(2*(n-1))*t)) =
      (row q c n).eval t := by
  rw [row_eval, row_eval, mul_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa using hk
  have hqk : q^(n*(n-1))*q^(k*(k-1)) =
      (q^(2*(n-1)))^k * q^((n-k)*(n-k-1)) := by
    rw [← pow_mul, ← pow_add, ← pow_add, exponent n k hkn]
  have htk : t^n = t^k * t^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  dsimp only [wt]
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, mul_comm (b q c (n-k)) (b q c k),
    div_pow, one_pow, mul_pow, htk]
  calc
    _ = (q^(n*(n-1))*q^(k*(k-1))) * t^(n-k) * b q c n /
        (b q c k * b q c (n-k)) / (q^(2*(n-1)))^k := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      field_simp
    _ = _ := by
      rw [hqk]
      simp only [div_eq_mul_inv]
      field_simp

private lemma pair (hq0 : 0 < q) (hq : q < 1) (h : Sep q n (row q c n) r)
    (i : ℕ) (hi : i < n) :
    r (n-1-i) = 1/(q^(2*(n-1))*r i) := by
  let s (j : ℕ) := 1/(q^(2*(n-1))*r (n-1-j))
  have hs (a b : ℕ) (hab : a < b) (hb : b < n) : s a < s b := by
    apply one_div_lt_one_div_of_lt
    · exact mul_pos (pow_pos hq0 _) (h.pos _ (by omega))
    · exact mul_lt_mul_of_pos_left (h.lt hq (by omega) (by omega)) (pow_pos hq0 _)
  have hr (j : ℕ) (hj : j < n) : (row q c n).eval (-s j) = 0 := by
    have hu : n-1-j < n := by omega
    have e := reciprocal hq0 c n (-r (n-1-j)) (neg_ne_zero.mpr (h.pos _ hu).ne')
    rw [h.root _ hu, mul_neg, div_neg_eq_neg_div] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ hq0.ne')
      (pow_ne_zero _ (neg_ne_zero.mpr (h.pos _ hu).ne')))
  rw [← h.unique hq hs hr (n-1-i) (by omega)]
  simp only [s, show n-1-(n-1-i) = i by omega]

private lemma both (hq0 : 0 < q) (hq : q < 1) (hc0 : 0 < c) (hc : c < 1)
    {s : ℕ → ℝ} (h : Sep q n (row q c n) r)
    (hs : Sep q (n+1) (row q c (n+1)) s) (i : ℕ) (hi : i < n) :
    s i < r i ∧ r i < q^2 * s (i+1) := by
  refine ⟨move_out hq0 hq hc0 hc h hs i hi, ?_⟩
  have he := move_out hq0 hq hc0 hc h hs (n-1-i) (by omega)
  rw [show n-1-i = n+1-1-(i+1) by omega, pair hq0 hq hs _ (by omega),
    show n+1-1-(i+1) = n-1-i by omega, pair hq0 hq h i hi] at he
  have a := h.pos i hi
  have b := hs.pos (i+1) (by omega)
  have hl := (one_div_lt_one_div (by positivity) (by positivity)).mp he
  rw [show 2*(n+1-1) = 2*(n-1)+2 by omega, pow_add, mul_assoc] at hl
  exact lt_of_mul_lt_mul_left hl (by positivity)

end
end RowSeparation

open RowSeparation

theorem solution (q θ : ℝ) (hq : 0 < q) (hq' : q < 1) (hθ : -1 < θ) :
    let c := q ^ (θ+1)
    ∃ r : (n : ℕ) → Fin n → ℝ,
      (∀ n, StrictMono (r n) ∧ (∀ i, 0 < r n i) ∧ (row q c n).leadingCoeff ≠ 0 ∧
        row q c n = Polynomial.C (row q c n).leadingCoeff *
          ∏ i, (Polynomial.X + Polynomial.C (r n i))) ∧
      ∀ (n : ℕ) (i : Fin n),
        r (n+1) ⟨i.val, by omega⟩ < r n i ∧
        r n i < q^2 * r (n+1) ⟨i.val+1, by omega⟩ := by
  let c := q ^ (θ+1)
  have hc : 0 < c := Real.rpow_pos_of_pos hq _
  have hc' : c < 1 := Real.rpow_lt_one hq.le hq' (by linarith)
  choose r hr using all_rows hq hq' hc hc'
  refine ⟨fun n i => r n i, ?_, ?_⟩
  · intro n
    refine ⟨fun _ j e => (hr n).lt hq' e j.isLt, fun i => (hr n).pos i i.isLt,
      (hr n).lead.ne', ?_⟩
    rw [Fin.prod_univ_eq_prod_range (fun j => X + C (r n j))]
    exact (hr n).factor hq'
  · exact fun n i => both hq hq' hc hc' (hr n) (hr (n+1)) i i.isLt
