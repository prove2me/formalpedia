-- Prove2me | solution 1 for TalagrandConc.TwoPoint.cor_2_3_2_tail
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:37:47.363843+00:00
-- url     : https://prove2.me/submissions/a9f10d23-c28c-41a6-aa89-22c8a958beeb

import Definitions.hex_09.hex_9d.Def_TalagrandConc_TwoPoint_Basic

open MeasureTheory TalagrandConc.TwoPoint
open scoped ENNReal NNReal

noncomputable section

private def momentCost (p t : ℝ) : ℝ := p * (1 - p) * t ^ 2 / 2 + |t| ^ 3

private lemma exp_quadratic_bound {t x : ℝ} (hx : |x| ≤ |t|) (ht : |t| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |t| ^ 3 := by
  have h := Real.exp_bound (hx.trans ht) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  have hpow : |x| ^ 3 ≤ |t| ^ 3 := by gcongr
  have hnonneg : 0 ≤ |x| ^ 3 := by positivity
  linarith [le_abs_self (Real.exp x - (0 + 1 + x + x ^ 2 / 2))]

/-- The centered Bernoulli increment contributes its variance at quadratic order. -/
private lemma two_point_moment {p t a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : |t| ≤ 1) (hab : |b - a| ≤ 1) :
    let m := (1 - p) * a + p * b
    (1 - p) * Real.exp (t * (a - m)) + p * Real.exp (t * (b - m))
      ≤ Real.exp (momentCost p t) := by
  dsimp only
  let m := (1 - p) * a + p * b
  change (1 - p) * Real.exp (t * (a - m)) + p * Real.exp (t * (b - m)) ≤ _
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have h₁ : a - m = -(p * (b - a)) := by dsimp [m]; ring
  have h₂ : b - m = (1 - p) * (b - a) := by dsimp [m]; ring
  have ha : |t * (a - m)| ≤ |t| := by
    rw [h₁, abs_mul, abs_neg, abs_mul, abs_of_nonneg hp]
    calc
      |t| * (p * |b - a|) ≤ |t| * (1 * 1) := by gcongr
      _ = |t| := by ring
  have hb : |t * (b - m)| ≤ |t| := by
    rw [h₂, abs_mul, abs_mul, abs_of_nonneg hq]
    have hq' : 1 - p ≤ 1 := by linarith
    calc
      |t| * ((1 - p) * |b - a|) ≤ |t| * (1 * 1) := by gcongr
      _ = |t| := by ring
  have hd : (b - a) ^ 2 ≤ 1 := by
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (b - a)) hab 2)
  calc
    _ ≤ (1 - p) * (1 + t * (a - m) + (t * (a - m)) ^ 2 / 2 + |t| ^ 3)
        + p * (1 + t * (b - m) + (t * (b - m)) ^ 2 / 2 + |t| ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_quadratic_bound ha ht) hq)
        (mul_le_mul_of_nonneg_left (exp_quadratic_bound hb ht) hp)
    _ = 1 + p * (1 - p) * t ^ 2 / 2 * (b - a) ^ 2 + |t| ^ 3 := by rw [h₁, h₂]; ring
    _ ≤ 1 + momentCost p t := by
      unfold momentCost
      have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ p * (1 - p) * t ^ 2 / 2 by positivity)
      linarith
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (momentCost p t)

open TalagrandCore (Ex W bw)

private lemma weight_nonneg {N : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : Fin N → Bool) : 0 ≤ W p x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [bw, hp, hp']

private lemma ex_succ {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    Ex p f = (1 - p) * Ex p (fun x => f (Fin.cons false x)) +
        p * Ex p (fun x => f (Fin.cons true x)) := by
  unfold Ex
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [e, Fin.consEquiv_apply, W, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, bw, Bool.cond_false, Bool.cond_true, Finset.mul_sum]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private lemma cons_hamming {n : ℕ} (b c : Bool) (x y : Fin n → Bool) :
    hammingDist (β := fun _ : Fin (n + 1) => Bool) (Fin.cons b x) (Fin.cons c y) = hammingDist x y + if b = c then 0 else 1 := by
  classical
  have sum_dist {j : ℕ} (u w : Fin j → Bool) :
      (∑ i : Fin j, if u i ≠ w i then 1 else 0) = hammingDist u w := by
    simpa [hammingDist] using (Finset.sum_boole (R := ℕ) (fun i => u i ≠ w i) Finset.univ)
  rw [← sum_dist, ← sum_dist, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : b = c <;> simp [h, Nat.add_comm]

/-- Condition on the first coordinate and apply the moment bound to each slice. -/
private lemma cube_moment {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : |t| ≤ 1)
    {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDist x y : ℝ)) :
    Ex p (fun x => Real.exp (t * (f x - Ex p f))) ≤ Real.exp (n * momentCost p t) := by
  induction n with
  | zero => simp [Ex, W]
  | succ n ih =>
    let f₀ := fun x : Fin n → Bool => f (Fin.cons false x)
    let f₁ := fun x : Fin n → Bool => f (Fin.cons true x)
    let a := Ex p f₀
    let b := Ex p f₁
    let m := Ex p f
    have hm : m = (1 - p) * a + p * b := ex_succ p f
    have ha := ih f₀ (fun x y => by simpa [f₀, cons_hamming] using hf (Fin.cons false x) (Fin.cons false y))
    have hb := ih f₁ (fun x y => by simpa [f₁, cons_hamming] using hf (Fin.cons true x) (Fin.cons true y))
    have hab : |b - a| ≤ 1 := by
      have hweights : ∑ x : Fin n → Bool, W p x = 1 := by
        have hone (j : ℕ) : Ex p (fun _ : Fin j → Bool => 1) = 1 := by
          induction j with
          | zero => simp [Ex, W]
          | succ j ih => rw [ex_succ, ih]; ring
        simpa [Ex] using hone n
      calc
        |b - a| = |∑ x : Fin n → Bool, W p x * (f₁ x - f₀ x)| := by
          simp only [b, a, Ex, mul_sub, Finset.sum_sub_distrib]
        _ ≤ ∑ x : Fin n → Bool, |W p x * (f₁ x - f₀ x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Fin n → Bool, W p x := by
          apply Finset.sum_le_sum
          intro x _
          rw [abs_mul, abs_of_nonneg (weight_nonneg hp hp' x), ← mul_one (W p x)]
          have h := hf (Fin.cons true x) (Fin.cons false x)
          have hₓ : |f₁ x - f₀ x| ≤ 1 := by simpa [f₀, f₁, cons_hamming] using h
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hₓ (weight_nonneg hp hp' x)
        _ = 1 := hweights
    have hshift (g : (Fin n → Bool) → ℝ) (u : ℝ) :
        Ex p (fun x => Real.exp (t * (g x - m))) =
          Real.exp (t * (u - m)) * Ex p (fun x => Real.exp (t * (g x - u))) := by
      unfold Ex
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      rw [show t * (g x - m) = t * (u - m) + t * (g x - u) by ring, Real.exp_add]
      ring
    rw [ex_succ]
    change (1 - p) * Ex p (fun x => Real.exp (t * (f₀ x - m))) +
      p * Ex p (fun x => Real.exp (t * (f₁ x - m))) ≤ _
    rw [hshift f₀ a, hshift f₁ b]
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
    calc
      _ ≤ (1 - p) * (Real.exp (t * (a - m)) * Real.exp (n * momentCost p t)) +
          p * (Real.exp (t * (b - m)) * Real.exp (n * momentCost p t)) := by gcongr
      _ = ((1 - p) * Real.exp (t * (a - m)) + p * Real.exp (t * (b - m))) *
          Real.exp (n * momentCost p t) := by ring
      _ ≤ Real.exp (momentCost p t) * Real.exp (n * momentCost p t) := by
        rw [hm]
        exact mul_le_mul_of_nonneg_right (two_point_moment hp hp' ht hab) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; push_cast; congr 1; ring

private instance productMeasure_probability (N : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (productMeasure N p) := by
  unfold productMeasure
  infer_instance

private lemma singleton_weight {N : ℕ} (p : unitInterval) (x : Fin N → Bool) :
    (productMeasure N p {x}).toReal = W (p : ℝ) x := by
  unfold productMeasure TalagrandCore.bernPi W
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply]
  cases x i
  · simp only [Bool.cond_false, bw]
    change ((1 - unitInterval.toNNReal p : ℝ≥0) : ℝ) = 1 - (p : ℝ)
    rw [NNReal.coe_sub (by exact_mod_cast p.property.2), NNReal.coe_one]
    rfl
  · simp [bw]

private lemma event_weight {N : ℕ} (p : unitInterval) (S : Set (Fin N → Bool)) [Fintype S] :
    (productMeasure N p S).toReal = ∑ x ∈ S.toFinset, W (p : ℝ) x := by
  classical
  conv_lhs => rw [← Set.coe_toFinset S, ← sum_measure_singleton]
  rw [ENNReal.toReal_sum (fun x _ => (measure_lt_top _ _).ne)]
  exact Finset.sum_congr rfl (fun x _ => singleton_weight p x)

private lemma event_exp_le {N : ℕ} (p : unitInterval) (f : (Fin N → Bool) → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDist x y : ℝ))
    (S : Set (Fin N → Bool)) [Fintype S] {t c : ℝ} (ht : |t| ≤ 1)
    (hc : ∀ x ∈ S, c ≤ t * (f x - Ex (p : ℝ) f)) :
    (productMeasure N p S).toReal * Real.exp c ≤ Real.exp (N * momentCost (p : ℝ) t) := by
  classical
  have hp := p.property.1
  have hp' := p.property.2
  calc
    _ = ∑ x ∈ S.toFinset, W (p : ℝ) x * Real.exp c := by rw [event_weight, Finset.sum_mul]
    _ ≤ ∑ x ∈ S.toFinset, W (p : ℝ) x * Real.exp (t * (f x - Ex (p : ℝ) f)) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc x (by simpa using hx)))
        (weight_nonneg hp hp' x)
    _ ≤ Ex (p : ℝ) (fun x => Real.exp (t * (f x - Ex (p : ℝ) f))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro x _ _
      exact mul_nonneg (weight_nonneg hp hp' x) (Real.exp_nonneg _)
    _ ≤ _ := cube_moment hp hp' ht f hf

private lemma hamming_attains {N : ℕ} {A : Set (Fin N → Bool)} (hA : A.Nonempty)
    (x : Fin N → Bool) : ∃ y ∈ A, hammingDistToSet A x = (hammingDist x y : ℝ≥0∞) := by
  classical
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image A.toFinset (hammingDist x)
    (by simpa using hA)
  have hyA : y ∈ A := by simpa using hy
  refine ⟨y, hyA, le_antisymm (iInf_le_of_le y (iInf_le_of_le hyA le_rfl)) ?_⟩
  refine le_iInf (fun z => le_iInf (fun hz => ?_))
  exact_mod_cast hmin z (by simpa using hz)

private lemma hamming_zero {N : ℕ} {A : Set (Fin N → Bool)} {x : Fin N → Bool}
    (hx : x ∈ A) : hammingDistToSet A x = 0 := by
  apply le_antisymm _ bot_le
  exact iInf_le_of_le x (iInf_le_of_le hx (by simp))

private lemma hamming_lipschitz {N : ℕ} {A : Set (Fin N → Bool)} (hA : A.Nonempty) :
    ∀ x y, |(hammingDistToSet A x).toReal - (hammingDistToSet A y).toReal|
      ≤ (hammingDist x y : ℝ) := by
  have h (x y : Fin N → Bool) : (hammingDistToSet A x).toReal ≤
      (hammingDist x y : ℝ) + (hammingDistToSet A y).toReal := by
    obtain ⟨z, hz, heq⟩ := hamming_attains hA y
    have hx : hammingDistToSet A x ≤ (hammingDist x z : ℝ≥0∞) :=
      iInf_le_of_le z (iInf_le_of_le hz le_rfl)
    have hle := ENNReal.toReal_mono (by simp : (hammingDist x z : ℝ≥0∞) ≠ ∞) hx
    simp only [ENNReal.toReal_natCast] at hle
    rw [heq, ENNReal.toReal_natCast]
    exact hle.trans (by exact_mod_cast hammingDist_triangle x y z)
  intro x y
  rw [abs_le]
  constructor
  · have h' := h y x
    rw [hammingDist_comm y x] at h'
    linarith
  · linarith [h x y]

private lemma full_measure_eq_univ {N : ℕ} {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) {A : Set (Fin N → Bool)}
    (hA : (productMeasure N p A).toReal = 1) : A = Set.univ := by
  classical
  have hf := (measure_lt_top (productMeasure N p) A).ne
  have hmeasure : productMeasure N p A = 1 := by
    rw [← ENNReal.ofReal_toReal hf, hA, ENNReal.ofReal_one]
  have hnull : productMeasure N p Aᶜ = 0 := by
    rw [measure_compl (Set.toFinite A).measurableSet hf, hmeasure, measure_univ, tsub_self]
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have hsub : ({x} : Set (Fin N → Bool)) ⊆ Aᶜ := Set.singleton_subset_iff.mpr hx
  have hz := le_antisymm ((measure_mono hsub).trans_eq hnull) zero_le
  have hpos : 0 < W (p : ℝ) x := by
    apply Finset.prod_pos
    intro i _
    cases x i <;> simp [bw, hp, hp']
  rw [← singleton_weight p x, hz, ENNReal.toReal_zero] at hpos
  exact (lt_irrefl _ hpos)

theorem solution :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ (N : ℕ), 0 < N → ∀ (A : Set (Fin N → Bool)), 0 < productMeasure N p A →
      ∀ k : ℝ,
        Real.sqrt (4 * (p : ℝ) * (1 - p) * N * Real.log (1 / (productMeasure N p A).toReal)) ≤ k →
        k ≤ (p : ℝ) * (1 - p) * N →
        productMeasure N p {x | ENNReal.ofReal k ≤ hammingDistToSet A x}
          ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * (p : ℝ) * (1 - p) * N)) *
                (k - Real.sqrt (2 * (p : ℝ) * (1 - p) * N *
                  Real.log (1 / (productMeasure N p A).toReal))) ^ 2
              + K * k ^ 3 / (((p : ℝ) * (1 - p)) ^ 3 * N ^ 2))) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro p hp hp' N hN A hA k hk hk'
  let v : ℝ := (p : ℝ) * (1 - p)
  let V : ℝ := v * N
  let P : ℝ := (productMeasure N p A).toReal
  let L : ℝ := Real.log (1 / P)
  let s : ℝ := Real.sqrt (2 * V * L)
  let r : ℝ := s / V
  let t : ℝ := (k - s) / V
  let T : ℝ := k / V
  let f : (Fin N → Bool) → ℝ := fun x => (hammingDistToSet A x).toReal
  let m : ℝ := Ex (p : ℝ) f
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp')
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hV : 0 < V := mul_pos hv hNr
  have hP : 0 < P := ENNReal.toReal_pos hA.ne' (measure_lt_top _ _).ne
  have hP' : P ≤ 1 := by
    simpa [P] using (ENNReal.toReal_mono (b := 1) (by simp) (prob_le_one (μ := productMeasure N p) (s := A)))
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hP).2 (by simpa using hP'))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = 2 * V * L := Real.sq_sqrt (by positivity)
  have hsk : s ≤ k := by
    apply le_trans (Real.sqrt_le_sqrt (show 2 * V * L ≤ 4 * V * L by
      nlinarith [mul_nonneg hV.le hL]))
    have hthreshold : 4 * V * L =
        4 * (p : ℝ) * (1 - p) * N * Real.log (1 / (productMeasure N p A).toReal) := by
      dsimp [V, v, L, P]
      ring
    rwa [hthreshold]
  have hkV : k ≤ V := hk'
  have hr : 0 ≤ r := div_nonneg hs hV.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsk) hV.le
  have hrT : r ≤ T := div_le_div_of_nonneg_right hsk hV.le
  have htT : t ≤ T := div_le_div_of_nonneg_right (by linarith) hV.le
  have hT : 0 ≤ T := ht.trans htT
  have hT₁ : T ≤ 1 := (div_le_one hV).2 hkV
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hA)
  have hf : ∀ x y, |f x - f y| ≤ (hammingDist x y : ℝ) := hamming_lipschitz hAne
  have hrV : r * V = s := div_mul_cancel₀ _ hV.ne'
  have htV : t * V = k - s := div_mul_cancel₀ _ hV.ne'
  have hLr : L = V * r ^ 2 / 2 := by
    dsimp [r]
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * V) hs₂]
  -- Use the lower tail at distance zero to bound the mean.
  have hMean : m ≤ s + N * r ^ 2 := by
    by_cases hr₀ : r = 0
    · have hL₀ : L = 0 := by rw [hLr, hr₀]; ring
      have hlog : L = -Real.log P := by rw [show L = Real.log (1 / P) by rfl, one_div, Real.log_inv]
      have hP₁ : P = 1 := by
        have h : Real.log P = 0 := by linarith
        rw [← Real.exp_log hP, h, Real.exp_zero]
      have hA₁ := full_measure_eq_univ hp hp' hP₁
      have hm₀ : m = 0 := by
        unfold m Ex
        apply Finset.sum_eq_zero
        intro x _
        simp [f, hamming_zero (show x ∈ A by simp [hA₁])]
      rw [hm₀]
      positivity
    · have hb := event_exp_le p f hf A (t := -r) (c := r * m)
        (by rw [abs_neg, abs_of_nonneg hr]; exact hrT.trans hT₁) (by
          intro x hx
          dsimp [f]
          rw [hamming_zero hx, ENNReal.toReal_zero]
          change r * m ≤ -r * (0 - m)
          ring_nf; rfl)
      change P * Real.exp (r * m) ≤ Real.exp (N * momentCost (p : ℝ) (-r)) at hb
      have hPexp : P = Real.exp (-L) := by
        rw [show L = Real.log (1 / P) by rfl, one_div, Real.log_inv, neg_neg, Real.exp_log hP]
      rw [hPexp, ← Real.exp_add, Real.exp_le_exp, momentCost, abs_neg, abs_of_nonneg hr] at hb
      have h := (mul_le_mul_iff_right₀ (lt_of_le_of_ne hr (Ne.symm hr₀))).mp
        (show r * m ≤ r * (s + N * r ^ 2) by
          rw [← hrV]
          rw [hLr] at hb
          dsimp [V, v] at hb ⊢
          linarith)
      exact h
  let S : Set (Fin N → Bool) := {x | ENNReal.ofReal k ≤ hammingDistToSet A x}
  have hb := event_exp_le p f hf S (t := t) (c := t * (k - m))
    (by rw [abs_of_nonneg ht]; exact htT.trans hT₁) (by
      intro x hx
      obtain ⟨y, _, hy⟩ := hamming_attains hAne x
      have hfin : hammingDistToSet A x ≠ ∞ := by simp [hy]
      have hle := ENNReal.toReal_mono hfin hx
      rw [ENNReal.toReal_ofReal (hs.trans hsk)] at hle
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle m) ht)
  have htail : (productMeasure N p S).toReal ≤
      Real.exp (N * momentCost (p : ℝ) t - t * (k - m)) := by
    apply (le_div_iff₀ (Real.exp_pos (t * (k - m)))).2 hb |>.trans_eq
    rw [Real.exp_sub]
  have htr : t * r ^ 2 ≤ T ^ 3 := by
    calc
      t * r ^ 2 ≤ T * T ^ 2 := by gcongr
      _ = _ := by ring
  have htt : t ^ 3 ≤ T ^ 3 := by gcongr
  have hexp : N * momentCost (p : ℝ) t - t * (k - m) ≤
      -(1 / (2 * V)) * (k - s) ^ 2 + 2 * N * T ^ 3 := calc
    _ ≤ N * momentCost (p : ℝ) t - t * (k - (s + N * r ^ 2)) := by
      have hh := mul_le_mul_of_nonneg_left hMean ht
      linarith
    _ = -(1 / (2 * V)) * (k - s) ^ 2 + N * (t ^ 3 + t * r ^ 2) := by
      have hshift : k - (s + N * r ^ 2) = t * V - N * r ^ 2 := by linarith [htV]
      rw [hshift, ← htV, momentCost, abs_of_nonneg ht]
      field_simp
      dsimp [V, v]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add htt htr) hNr.le
      linarith
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_lt_top _ _).ne (Real.exp_nonneg _)).2
  apply htail.trans (Real.exp_le_exp.mpr (hexp.trans_eq ?_))
  congr 1
  · unfold s V v L P
    ring_nf
  · dsimp [T, V, v]
    field_simp
