-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P42.iidCovering
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T07:28:20.726921+00:00
-- url     : https://prove2.me/submissions/4618901e-cf33-4728-a598-7505f877fe56

import Definitions.hex_ad.hex_3a.Def_QAlgorithms_Papers_Independent_Intakethird100_P42

noncomputable section

open scoped BigOperators
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open QAlgorithms.Papers.Independent.Gap48.P20 (Copies)
open QAlgorithms.Papers.Independent.Information100.P27 (IsProbability shannon)
open QAlgorithms.Papers.Independent.Intakethird100.P42

attribute [local instance] Classical.decEq Classical.propDecidable

private def avg {A : Type} [Fintype A] (p f : A → ℝ) : ℝ := ∑ a, p a * f a

private def mass {A : Type} [Fintype A] (p : A → ℝ) (E : A → Prop) : ℝ :=
  ∑ a, if E a then p a else 0

private theorem iid_nonneg {A : Type} (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    {n : ℕ} (w : Copies A n) : 0 ≤ wordProb p n w :=
  Finset.prod_nonneg fun _ _ => hp _

private theorem avg_iid_prod {A : Type} [Fintype A] {n : ℕ} (p : A → ℝ)
    (f : Fin n → A → ℝ) :
    avg (wordProb p n) (fun w => ∏ i, f i (w i)) = ∏ i, avg p (f i) := by
  unfold avg
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib ..).symm

private theorem iid_prob {A : Type} [Fintype A] (p : A → ℝ) (hp : IsProbability p)
    (n : ℕ) : IsProbability (wordProb p n) := by
  refine ⟨iid_nonneg p hp.1, ?_⟩
  simp only [wordProb, ← Fintype.sum_pow, hp.2, one_pow]

private theorem avg_iid_coord {A : Type} [Fintype A] {n : ℕ} {p : A → ℝ}
    (hp : IsProbability p) (f : A → ℝ) (i : Fin n) :
    avg (wordProb p n) (fun w => f (w i)) = avg p f := by
  let g : Fin n → A → ℝ := fun j a => if j = i then f a else 1
  have hg (w : Copies A n) : (∏ j, g j (w j)) = f (w i) := by
    simp [g]
  simp_rw [← hg]
  rw [avg_iid_prod]
  have hg' (j : Fin n) : avg p (g j) = if j = i then avg p f else 1 := by
    by_cases h : j = i
    · simp [g, h]
    · simp [g, h, avg, hp.2]
  simp [hg', Finset.prod_ite_eq']

private theorem avg_iid_cross {A : Type} [Fintype A] {n : ℕ} {p : A → ℝ}
    (hp : IsProbability p) (f : A → ℝ) {i j : Fin n} (hij : i ≠ j) :
    avg (wordProb p n) (fun w => f (w i) * f (w j)) = avg p f * avg p f := by
  let g : Fin n → A → ℝ := fun k a =>
    (if k = i then f a else 1) * (if k = j then f a else 1)
  have hg (w : Copies A n) : (∏ k, g k (w k)) = f (w i) * f (w j) := by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [← hg]
  rw [avg_iid_prod]
  have hg' (k : Fin n) : avg p (g k) =
      (if k = i then avg p f else 1) * (if k = j then avg p f else 1) := by
    by_cases hki : k = i
    · simp [g, hki, hij]
    · by_cases hkj : k = j <;> simp [g, hki, hkj, hij.symm, avg, hp.2]
  simp only [hg', Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- A finite-alphabet weak law, with the deviation written for a sum. -/
private theorem iid_deviation {A : Type} [Fintype A] {p : A → ℝ}
    (hp : IsProbability p) (f : A → ℝ) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      mass (wordProb p n) (fun w => (n : ℝ) * d ≤
        |(∑ i, f (w i)) - (n : ℝ) * avg p f|) ≤ η := by
  let g : A → ℝ := fun a => f a - avg p f
  have hcenter : avg p g = 0 := by
    simp only [avg, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul,
      sub_self]
  let v := avg p (fun a => g a ^ 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (v / (d ^ 2 * η))
  refine ⟨N, fun n hn hnpos => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hvar : avg (wordProb p n) (fun w => (∑ i, g (w i)) ^ 2) = (n : ℝ) * v := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
            avg (wordProb p n) (fun w => g (w i) * g (w j)) := by
        have hexpand (w : Copies A n) : (∑ i, g (w i)) ^ 2 =
            ∑ i, ∑ j, g (w i) * g (w j) := by
          rw [pow_two, Finset.sum_mul_sum]
        simp only [avg, hexpand, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ _ : Fin n, v := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · exact avg_iid_coord hp (fun a => g a * g a) i |>.trans (by simp [v, pow_two])
        · intro j _ hji
          rw [avg_iid_cross hp g hji.symm, hcenter, mul_zero]
        · simp
      _ = _ := by simp
  have hsum (w : Copies A n) :
      (∑ i, g (w i)) = (∑ i, f (w i)) - (n : ℝ) * avg p f := by
    simp [g, Finset.sum_sub_distrib, mul_comm]
  have hcoef : v ≤ (n : ℝ) * (d ^ 2 * η) :=
    (div_le_iff₀ (by positivity)).mp (hN.le.trans (by exact_mod_cast hn))
  have hbound : (n : ℝ) * v ≤ η * ((n : ℝ) * d) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * (d ^ 2 * η)) := mul_le_mul_of_nonneg_left hcoef hn'.le
      _ = _ := by ring
  apply (le_of_mul_le_mul_right _ (show 0 < ((n : ℝ) * d) ^ 2 by positivity))
  calc
    _ ≤ avg (wordProb p n) (fun w => (∑ i, g (w i)) ^ 2) := by
      rw [mass, Finset.sum_mul, avg]
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · have hw' : ((n : ℝ) * d) ^ 2 ≤ (∑ i, g (w i)) ^ 2 := by
          rw [hsum, ← sq_abs ((∑ i, f (w i)) - (n : ℝ) * avg p f)]
          exact pow_le_pow_left₀ (by positivity) hw 2
        exact mul_le_mul_of_nonneg_left hw' (iid_nonneg p hp.1 w)
      · simpa only [zero_mul] using mul_nonneg (iid_nonneg p hp.1 w) (sq_nonneg _)
    _ ≤ _ := hvar ▸ hbound

private theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  have ht' : 0 < 1 + t := by linarith
  calc
    _ = (Real.exp t)⁻¹ := Real.exp_neg _
    _ ≤ (1 + t)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) ht').2 (by linarith [Real.add_one_le_exp t])
    _ ≤ _ := by
      rw [inv_eq_one_div, div_le_iff₀ ht']
      nlinarith [mul_nonneg (sq_nonneg t) ht]

/-- A relative lower-tail estimate for independent bounded nonnegative samples. -/
private theorem iid_lower_tail {A : Type} [Fintype A] {p : A → ℝ}
    (hp : IsProbability p) (f : A → ℝ) {B eps : ℝ} (hB : 0 < B)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ B) (heps : 0 < eps) {M : ℕ} (hM : 1 ≤ M) :
    mass (wordProb p M) (fun w => (∑ i, f (w i)) / M < (1 - eps) * avg p f) ≤
      Real.exp (-(1 / 4 : ℝ) * M * eps ^ 2 * (avg p f / B)) := by
  let u : A → ℝ := fun a => f a / B
  let t : ℝ := eps / 2
  let level : ℝ := t * (1 - eps) * M * avg p u
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hμ : avg p u = avg p f / B := by simp [avg, u, Finset.sum_div, mul_div_assoc]
  have hmgf : avg p (fun a => Real.exp (-t * u a)) ≤
      Real.exp (-(t - t ^ 2) * avg p u) := by
    have hchord (a : A) : Real.exp (-t * u a) ≤ 1 - (t - t ^ 2) * u a := by
      have hu0 : 0 ≤ u a := div_nonneg (hf a).1 hB.le
      have hu1 : u a ≤ 1 := (div_le_one hB).mpr (hf a).2
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
        (sub_nonneg.mpr hu1) hu0 (show 1 - u a + u a = 1 by ring)
      calc
        _ ≤ (1 - u a) + u a * Real.exp (-t) := by
          simpa only [smul_eq_mul, mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, mul_comm] using h
        _ ≤ (1 - u a) + u a * (1 - t + t ^ 2) := by
          gcongr
          exact exp_neg_le_quadratic ht
        _ = _ := by ring
    calc
      _ ≤ avg p (fun a => 1 - (t - t ^ 2) * u a) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (hchord a) (hp.1 a)
      _ = 1 + (-(t - t ^ 2) * avg p u) := by
        simp only [avg, mul_sub, mul_one, mul_left_comm (p _), Finset.sum_sub_distrib,
          ← Finset.mul_sum, hp.2]
        ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(t - t ^ 2) * avg p u)]
  calc
    _ ≤ avg (wordProb p M) (fun w => Real.exp (level + ∑ i, -t * u (w i))) := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · have hsum : (∑ i, u (w i)) ≤ (1 - eps) * M * avg p u := by
          have h := ((div_lt_iff₀ hMr).mp hw).le
          rw [hμ, Finset.sum_congr rfl (fun i _ => show u (w i) = f (w i) / B from rfl),
            ← Finset.sum_div, ← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hB.le
          simpa only [mul_right_comm (1 - eps) _ (M : ℝ)] using h
        have hexp : 0 ≤ level + ∑ i, -t * u (w i) := by
          rw [← Finset.mul_sum]
          dsimp only [level]
          linarith [mul_le_mul_of_nonneg_left hsum ht]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_exp hexp) (iid_nonneg p hp.1 w)
      · exact mul_nonneg (iid_nonneg p hp.1 w) (Real.exp_pos _).le
    _ = Real.exp level * ∏ _ : Fin M, avg p (fun a => Real.exp (-t * u a)) := by
      simp only [Real.exp_add, Real.exp_sum]
      calc
        _ = Real.exp level * avg (wordProb p M) (fun w => ∏ i, Real.exp (-t * u (w i))) := by
          simp only [avg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := congrArg (Real.exp level * ·)
          (avg_iid_prod p (fun _ : Fin M => fun a => Real.exp (-t * u a)))
    _ ≤ Real.exp level * ∏ _ : Fin M, Real.exp (-(t - t ^ 2) * avg p u) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (hp.1 a) (Real.exp_pos _).le) (fun _ _ => hmgf))
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [level, t]
      rw [← hμ]
      ring

private theorem mass_mono {A : Type} [Fintype A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {E F : A → Prop} (h : ∀ a, E a → F a) : mass p E ≤ mass p F := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : E a
  · simp [ha, h a ha]
  · by_cases hb : F a <;> simp [ha, hb, hp a]

private theorem mass_union {A : Type} [Fintype A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {I : Type} (s : Finset I) (E : I → A → Prop) :
    mass p (fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, mass p (E i) := by
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with h
  · obtain ⟨i, hi, hE⟩ := h
    calc
      p a = (if E i a then p a else 0) := by rw [if_pos hE]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if E j a then p a else 0)
        (fun j _ => by split_ifs <;> first | exact hp a | exact le_rfl) hi
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact hp a | exact le_rfl

private theorem marginal_prob {X Y : Type} [Fintype X] [Fintype Y]
    {q : Y → ℝ} {P : Y → X → ℝ} (hq : IsProbability q) (hP : ∀ y, IsProbability (P y)) :
    IsProbability (coveringMarginal q P) := by
  refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hq.1 y) ((hP y).1 x), ?_⟩
  simp only [coveringMarginal]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun y => (hP y).2, mul_one, hq.2]

private theorem product_prob {X Y : Type} [Fintype X] {P : Y → X → ℝ}
    (hP : ∀ y, IsProbability (P y)) {n : ℕ} (w : Copies Y n) :
    IsProbability (productConditional P n w) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (hP (w i)).1 (x i), ?_⟩
  simp only [productConditional, ← Fintype.prod_sum, fun y => (hP y).2, Finset.prod_const_one]

private theorem block_marginal {X Y : Type} [Fintype Y]
    (q : Y → ℝ) (P : Y → X → ℝ) {n : ℕ} (x : Copies X n) :
    coveringMarginal (wordProb q n) (productConditional P n) x =
      wordProb (coveringMarginal q P) n x := by
  simp only [coveringMarginal, wordProb, productConditional, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => q y * P y (x i))).symm

private def surprise (r : ℝ) : ℝ := -Real.logb 2 r

private theorem surprise_word {A : Type} (p : A → ℝ) {n : ℕ} (w : Copies A n)
    (hw : wordProb p n w ≠ 0) :
    (∑ i, surprise (p (w i))) = surprise (wordProb p n w) := by
  have h := Finset.prod_ne_zero_iff.mp hw
  simp only [surprise, wordProb, Real.logb_prod _ _ h, Finset.sum_neg_distrib]

private theorem avg_surprise {A : Type} [Fintype A] (p : A → ℝ) :
    avg p (fun a => surprise (p a)) = shannon p := by
  simp [avg, surprise, shannon, Finset.sum_neg_distrib]

private theorem marginal_typical {X : Type} [Fintype X] {p : X → ℝ}
    (hp : IsProbability p) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      mass (wordProb p n) (fun w => wordProb p n w <
        ((2 : ℝ) ^ ((n : ℝ) * (shannon p + d)))⁻¹) ≤ η := by
  obtain ⟨N, hN⟩ := iid_deviation hp (fun a => surprise (p a)) hd hη
  refine ⟨N, fun n hn hnpos => le_trans ?_ (hN n hn hnpos)⟩
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : 0 < wordProb p n w
  · by_cases hbad : wordProb p n w < ((2 : ℝ) ^ ((n : ℝ) * (shannon p + d)))⁻¹
    · have hbad' := hbad
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hbad'
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hw hbad'
      rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
      have hdev : (n : ℝ) * d ≤
          |(∑ i, surprise (p (w i))) - (n : ℝ) * avg p (fun a => surprise (p a))| := by
        rw [avg_surprise, surprise_word p w hw.ne']
        apply le_trans _ (le_abs_self _)
        dsimp [surprise]
        linarith
      rw [if_pos hbad, if_pos hdev]
    · rw [if_neg hbad]
      split_ifs <;> first | exact hw.le | exact le_rfl
  · have hzero := le_antisymm (le_of_not_gt hw) (iid_nonneg p hp.1 w)
    simp [hzero]

private def joint {X Y : Type} (q : Y → ℝ) (P : Y → X → ℝ) (a : Y × X) : ℝ :=
  q a.1 * P a.1 a.2

private theorem joint_prob {X Y : Type} [Fintype X] [Fintype Y]
    {q : Y → ℝ} {P : Y → X → ℝ} (hq : IsProbability q) (hP : ∀ y, IsProbability (P y)) :
    IsProbability (joint q P) := by
  refine ⟨fun a => mul_nonneg (hq.1 a.1) ((hP a.1).1 a.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint, ← Finset.mul_sum, fun y => (hP y).2, mul_one, hq.2]

private def pairWords {X Y : Type} (n : ℕ) : Copies Y n × Copies X n ≃ Copies (Y × X) n where
  toFun w i := (w.1 i, w.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv := by intro w; rfl
  right_inv := by intro w; rfl

private theorem conditional_typical {X Y : Type} [Fintype X] [Fintype Y]
    {q : Y → ℝ} {P : Y → X → ℝ} (hq : IsProbability q) (hP : ∀ y, IsProbability (P y))
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      (∑ y : Copies Y n, ∑ x : Copies X n,
        if ((2 : ℝ) ^ ((n : ℝ) * ((∑ a, q a * shannon (P a)) - d)))⁻¹ <
            productConditional P n y x then wordProb q n y * productConditional P n y x else 0) ≤ η := by
  let t : Y × X → ℝ := fun a => P a.1 a.2
  have hmean : avg (joint q P) (fun a => surprise (t a)) = ∑ y, q y * shannon (P y) := by
    rw [avg, Fintype.sum_prod_type]
    simp only [joint, t, mul_assoc, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => congrArg (q y * ·) (avg_surprise (P y))
  obtain ⟨N, hN⟩ := iid_deviation (joint_prob hq hP) (fun a => surprise (t a)) hd hη
  refine ⟨N, fun n hn hnpos => le_trans ?_ (hN n hn hnpos)⟩
  let B := ((2 : ℝ) ^ ((n : ℝ) * ((∑ a, q a * shannon (P a)) - d)))⁻¹
  let F : Copies (Y × X) n → ℝ := fun w => if B < wordProb t n w then wordProb (joint q P) n w else 0
  calc
    _ = ∑ w, F w := by
      rw [← (pairWords n).sum_comp F, Fintype.sum_prod_type]
      simp only [F, B, pairWords, Equiv.coe_fn_mk, wordProb, joint,
        Finset.prod_mul_distrib, productConditional, t]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      dsimp only [F]
      by_cases hbad : B < wordProb t n w
      · have hw : 0 < wordProb t n w := lt_trans (by dsimp [B]; positivity) hbad
        have hbad' := hbad
        dsimp [B] at hbad'
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hbad'
        have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hbad'
        rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
        have hdev : (n : ℝ) * d ≤
            |(∑ i, surprise (t (w i))) - (n : ℝ) * avg (joint q P) (fun a => surprise (t a))| := by
          rw [hmean, surprise_word t w hw.ne']
          apply le_trans _ (neg_le_abs _)
          dsimp [surprise]
          linarith
        rw [if_pos hbad, if_pos hdev]
      · rw [if_neg hbad]
        split_ifs <;> first | exact iid_nonneg _ (joint_prob hq hP).1 w | exact le_rfl

private def rowEncoder {X : Type} [Fintype X] {M : ℕ} (A : Fin M → X → ℝ)
    (hA : ∀ i x, 0 ≤ A i x) (hM : (0 : ℝ) < M) : CoverEncoder X M :=
  ⟨fun x i => if (∑ j, A j x) = 0 then (M : ℝ)⁻¹ else A i x / ∑ j, A j x, by
    intro x
    dsimp only
    have hm : 0 ≤ ∑ j, A j x := Finset.sum_nonneg fun j _ => hA j x
    constructor
    · intro i
      split_ifs
      · exact (inv_pos.mpr hM).le
      · exact div_nonneg (hA i x) hm
    · by_cases h : (∑ j, A j x) = 0
      · simp [h, hM.ne']
      · simp only [if_neg h, ← Finset.sum_div, div_self h]⟩

private theorem rowEncoder_l1 {X : Type} [Fintype X] {M : ℕ} (A : Fin M → X → ℝ)
    (hA : ∀ i x, 0 ≤ A i x) (hM : (0 : ℝ) < M) (x : X) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i, |A i x - p * (rowEncoder A hA hM).val x i|) = |(∑ i, A i x) - p| := by
  dsimp only [rowEncoder]
  let m : ℝ := ∑ j, A j x
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => hA i x
  by_cases hm : m = 0
  · have hzero (i : Fin M) : A i x = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => hA j x) (Finset.mem_univ i)).trans hm.le)
        (hA i x)
    change (∑ i, |A i x - p * (if m = 0 then (M : ℝ)⁻¹ else A i x / m)|) = |m - p|
    simp [hm, hzero, abs_of_nonneg hp, hM.ne', mul_left_comm (M : ℝ) p]
  · change (∑ i, |A i x - p * (if m = 0 then (M : ℝ)⁻¹ else A i x / m)|) = |m - p|
    simp only [if_neg hm]
    have hf (i : Fin M) : A i x - p * (A i x / m) = (A i x / m) * (m - p) := by
      field_simp [hm]
    have habs (i : Fin M) : |A i x / m| = A i x / m := abs_of_nonneg (div_nonneg (hA i x) hm0)
    simp only [hf, abs_mul, habs, ← Finset.sum_mul, ← Finset.sum_div]
    rw [show (∑ i, A i x) = m from rfl, div_self hm, one_mul]

private def bookWeights {X Y : Type} {M : ℕ} (P : Y → X → ℝ) (book : Fin M → Y)
    (i : Fin M) (x : X) : ℝ := P (book i) x / M

private theorem bookWeights_nonneg {X Y : Type} [Fintype X] {M : ℕ} {P : Y → X → ℝ}
    (hP : ∀ y, IsProbability (P y)) (book : Fin M → Y) (i : Fin M) (x : X) :
    0 ≤ bookWeights P book i x := div_nonneg ((hP _).1 _) (by positivity)

private theorem encoder_error {X Y : Type} [Fintype X] [Fintype Y]
    {q : Y → ℝ} {P : Y → X → ℝ} (hq : IsProbability q) (hP : ∀ y, IsProbability (P y))
    {M : ℕ} (hM : (0 : ℝ) < M) (book : Fin M → Y) :
    coveringError q P M book (rowEncoder (bookWeights P book) (bookWeights_nonneg hP book) hM) =
      2 - 2 * ∑ x, min (coveringMarginal q P x) (∑ i, bookWeights P book i x) := by
  let p := coveringMarginal q P
  let a := bookWeights P book
  have hpsum : ∑ x, p x = 1 := (marginal_prob hq hP).2
  have hasum : ∑ x, ∑ i, a i x = 1 := by
    rw [Finset.sum_comm]
    simp only [a, bookWeights, ← Finset.sum_div, fun i => (hP (book i)).2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hM.ne']
  unfold coveringError
  rw [Finset.sum_comm]
  change ∑ x, ∑ i, |a i x - p x * (rowEncoder a (bookWeights_nonneg hP book) hM).val x i| = _
  have hrow (x : X) :
      (∑ i, |a i x - p x * (rowEncoder a (bookWeights_nonneg hP book) hM).val x i|) =
        |(∑ i, a i x) - p x| := rowEncoder_l1 a (bookWeights_nonneg hP book) hM x
          ((marginal_prob hq hP).1 x)
  simp only [hrow]
  have hf (x : X) : |(∑ i, a i x) - p x| = (∑ i, a i x) + p x - 2 * min (p x) (∑ i, a i x) := by
    rcases le_total (p x) (∑ i, a i x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right h]; ring
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, hasum]
  change 1 + 1 - 2 * (∑ x, min (p x) (∑ i, a i x)) = 2 - 2 * ∑ x, min (p x) (∑ i, a i x)
  ring

private def trim {X Y : Type} (T : Finset X) (B : ℝ) (P : Y → X → ℝ) (x : X) (y : Y) : ℝ :=
  if x ∈ T ∧ P y x ≤ B then P y x else 0

/-- Removing atypical pairs loses at most the sum of the two exceptional masses. -/
private theorem trim_mass {X Y : Type} [Fintype X] [Fintype Y] {q : Y → ℝ} {P : Y → X → ℝ}
    (hq : IsProbability q) (hP : ∀ y, IsProbability (P y)) (T : Finset X) (B : ℝ) {η : ℝ}
    (hT : mass (coveringMarginal q P) (fun x => x ∉ T) ≤ η)
    (hB : (∑ y, ∑ x, if B < P y x then q y * P y x else 0) ≤ η) :
    1 - 2 * η ≤ ∑ x, avg q (trim T B P x) := by
  have htotal : ∑ x, ∑ y, q y * P y x = 1 := (marginal_prob hq hP).2
  have hsplit : ∑ x, ∑ y, q y * P y x ≤ (∑ x, avg q (trim T B P x)) +
      mass (coveringMarginal q P) (fun x => x ∉ T) +
        ∑ y, ∑ x, if B < P y x then q y * P y x else 0 := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    simp only [mass, coveringMarginal, avg, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ T
    · rw [if_neg (not_not_intro hx), add_zero, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : B < P y x
      · simp [trim, hx, hy, not_le.mpr hy]
      · simp [trim, hx, hy, le_of_not_gt hy]
    · rw [if_pos hx]
      have hd : (0 : ℝ) ≤ ∑ y, if B < P y x then q y * P y x else 0 := by
        apply Finset.sum_nonneg
        intro y _
        split_ifs <;> first | exact mul_nonneg (hq.1 y) ((hP y).1 x) | exact le_rfl
      simpa [trim, hx] using le_add_of_nonneg_right (a := ∑ y, q y * P y x) hd
  rw [htotal] at hsplit
  linarith

private theorem finite_covering {X Y : Type} [Fintype X] [Fintype Y]
    {q : Y → ℝ} {P : Y → X → ℝ} (hq : IsProbability q) (hP : ∀ y, IsProbability (P y))
    {M : ℕ} (hM : 1 ≤ M) {eps α β : ℝ} (heps : 0 < eps) (hα : 0 < α) (hβ : 0 < β)
    (T : Finset X) (hcard : (T.card : ℝ) ≤ α)
    (hmass : 1 - eps / 4 ≤ ∑ x, avg q (trim T β⁻¹ P x)) :
    ∃ select : (Fin M → Y) → CoverEncoder X M,
      mass (wordProb q M) (fun book => 5 * eps ≤ coveringError q P M book (select book)) ≤
        2 * α * Real.exp (-(1 / 4 : ℝ) * M * eps ^ 3 * β / α) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let select : (Fin M → Y) → CoverEncoder X M := fun book =>
    rowEncoder (bookWeights P book) (bookWeights_nonneg hP book) hMr
  let p := coveringMarginal q P
  let Z := trim T β⁻¹ P
  let μ : X → ℝ := fun x => avg q (Z x)
  have hZ (x : X) (y : Y) : 0 ≤ Z x y ∧ Z x y ≤ β⁻¹ ∧ Z x y ≤ P y x := by
    dsimp only [Z, trim]
    split_ifs with h
    · exact ⟨(hP y).1 x, h.2, le_rfl⟩
    · exact ⟨le_rfl, (inv_pos.mpr hβ).le, (hP y).1 x⟩
  have hμ0 (x : X) : 0 ≤ μ x := Finset.sum_nonneg fun y _ => mul_nonneg (hq.1 y) (hZ x y).1
  have hμp (x : X) : μ x ≤ p x :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hZ x y).2.2 (hq.1 y)
  have hp := marginal_prob hq hP
  have ha0 (book : Fin M → Y) (x : X) : 0 ≤ ∑ i, bookWeights P book i x :=
    Finset.sum_nonneg fun i _ => bookWeights_nonneg hP book i x
  have hRHS0 : 0 ≤ 2 * α * Real.exp (-(1 / 4 : ℝ) * M * eps ^ 3 * β / α) := by positivity
  refine ⟨select, ?_⟩
  by_cases heps1 : eps ≤ 1
  swap
  · have hnone (book : Fin M → Y) : ¬5 * eps ≤ coveringError q P M book (select book) := by
      have ho : 0 ≤ ∑ x, min (p x) (∑ i, bookWeights P book i x) :=
        Finset.sum_nonneg fun x _ => le_min (hp.1 x) (ha0 book x)
      rw [show select book = _ from rfl, encoder_error hq hP hMr book]
      change ¬5 * eps ≤ 2 - 2 * ∑ x, min (p x) (∑ i, bookWeights P book i x)
      linarith
    simpa [mass, hnone] using hRHS0
  let S : Finset X := T.filter fun x => eps / α ≤ μ x
  have hsub : S ⊆ T := Finset.filter_subset _ _
  have hcardS : (S.card : ℝ) ≤ α :=
    (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ T.card).trans hcard
  have hμT (x : X) (hx : x ∉ T) : μ x = 0 := by simp [μ, Z, avg, trim, hx]
  have hlow : (∑ x, μ x) ≤ (∑ x ∈ S, μ x) + eps := by
    calc
      _ = ∑ x ∈ T, μ x := (Finset.sum_subset (Finset.subset_univ T) fun x _ => hμT x).symm
      _ ≤ ∑ x ∈ T, ((if eps / α ≤ μ x then μ x else 0) + eps / α) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs with hx
        · exact le_add_of_nonneg_right (div_nonneg heps.le hα.le)
        · simpa using (le_of_not_ge hx)
      _ = (∑ x ∈ S, μ x) + (T.card : ℝ) * (eps / α) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_right hcard (div_nonneg heps.le hα.le)
        rw [show α * (eps / α) = eps by field_simp] at hc
        exact add_le_add_right hc _
  have hSsum : ∑ x ∈ S, μ x ≤ 1 := by
    calc
      _ ≤ ∑ x ∈ S, p x := Finset.sum_le_sum fun x _ => hμp x
      _ ≤ ∑ x, p x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => hp.1 x
      _ = 1 := hp.2
  let bad : X → (Fin M → Y) → Prop := fun x book =>
    (∑ i, Z x (book i)) / M < (1 - eps) * μ x
  have hImplies (book : Fin M → Y) (hbad : 5 * eps ≤ coveringError q P M book (select book)) :
      ∃ x ∈ S, bad x book := by
    by_contra! hgood
    have hmin (x : X) (hx : x ∈ S) :
        (1 - eps) * μ x ≤ min (p x) (∑ i, bookWeights P book i x) := by
      apply le_min
      · exact (show (1 - eps) * μ x ≤ μ x by nlinarith [mul_nonneg heps.le (hμ0 x)]).trans (hμp x)
      · apply (le_of_not_gt (hgood x hx)).trans
        simp only [bookWeights, ← Finset.sum_div]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hZ x (book i)).2.2) hMr.le
    have hover : (1 - eps) * (∑ x ∈ S, μ x) ≤ ∑ x, min (p x) (∑ i, bookWeights P book i x) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hmin).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) fun x _ _ => le_min (hp.1 x) (ha0 book x))
    have hmul : eps * (∑ x ∈ S, μ x) ≤ eps := by simpa using mul_le_mul_of_nonneg_left hSsum heps.le
    have hLower : 1 - eps / 4 ≤ ∑ x, μ x := hmass
    rw [show select book = _ from rfl, encoder_error hq hP hMr book] at hbad
    change 5 * eps ≤ 2 - 2 * ∑ x, min (p x) (∑ i, bookWeights P book i x) at hbad
    linarith
  let bound := Real.exp (-(1 / 4 : ℝ) * M * eps ^ 3 * β / α)
  have htail (x : X) (hx : x ∈ S) : mass (wordProb q M) (bad x) ≤ bound := by
    have hm : eps / α ≤ μ x := (Finset.mem_filter.mp hx).2
    have ht := iid_lower_tail hq (Z x) (inv_pos.mpr hβ) (fun y => ⟨(hZ x y).1, (hZ x y).2.1⟩)
      heps hM
    apply ht.trans
    apply Real.exp_le_exp.mpr
    have hc : 0 ≤ (1 / 4 : ℝ) * M * eps ^ 2 * β := by positivity
    have h := mul_le_mul_of_nonneg_left hm hc
    change -(1 / 4 : ℝ) * M * eps ^ 2 * (μ x / β⁻¹) ≤ -(1 / 4 : ℝ) * M * eps ^ 3 * β / α
    simp only [div_inv_eq_mul] at *
    calc
      _ = -(((1 / 4 : ℝ) * M * eps ^ 2 * β) * μ x) := by ring
      _ ≤ -(((1 / 4 : ℝ) * M * eps ^ 2 * β) * (eps / α)) := neg_le_neg h
      _ = _ := by ring
  have hbound0 : 0 ≤ bound := (Real.exp_pos _).le
  calc
    _ ≤ mass (wordProb q M) (fun book => ∃ x ∈ S, bad x book) :=
      mass_mono (iid_nonneg q hq.1) hImplies
    _ ≤ ∑ x ∈ S, mass (wordProb q M) (bad x) := mass_union (iid_nonneg q hq.1) S bad
    _ ≤ ∑ _ ∈ S, bound := Finset.sum_le_sum htail
    _ = (S.card : ℝ) * bound := by simp
    _ ≤ 2 * α * bound := mul_le_mul_of_nonneg_right (by linarith) hbound0

/-- IID covering for every positive codebook size, with a selector on all books. -/
theorem solution :
    ∃ kappa : ℝ, 0 < kappa ∧
      ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
        (q : Y → ℝ) (P : Y → X → ℝ),
        IsProbability q → (∀ y, IsProbability (P y)) →
        ∃ c : ℝ, 0 < c ∧ ∀ eps > (0 : ℝ), ∀ delta > (0 : ℝ), ∃ N : ℕ,
          ∀ n ≥ N, 1 ≤ n → ∀ M : ℕ, 1 ≤ M →
            let alpha := (2 : ℝ) ^ ((n : ℝ) *
              (shannon (coveringMarginal q P) + c * delta))
            let beta := (2 : ℝ) ^ ((n : ℝ) *
              ((∑ y, q y * shannon (P y)) - c * delta))
            ∃ select : (Fin M → Copies Y n) → CoverEncoder (Copies X n) M,
              bookProbability q n M (fun book => 5 * eps ≤
                coveringError (wordProb q n) (productConditional P n) M book (select book)) ≤
                  2 * alpha * Real.exp (-kappa * M * eps ^ 3 * beta / alpha) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro X Y _ _ _ _ q P hq hP
  refine ⟨1, zero_lt_one, ?_⟩
  intro eps heps delta hdelta
  let p := coveringMarginal q P
  have hη : 0 < eps / 8 := by positivity
  obtain ⟨NX, hNX⟩ := marginal_typical (marginal_prob hq hP) hdelta hη
  obtain ⟨NXY, hNXY⟩ := conditional_typical hq hP hdelta hη
  refine ⟨max NX NXY, fun n hn hnpos M hM => ?_⟩
  simp only [one_mul]
  let α := (2 : ℝ) ^ ((n : ℝ) * (shannon p + delta))
  let β := (2 : ℝ) ^ ((n : ℝ) * ((∑ y, q y * shannon (P y)) - delta))
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  let T : Finset (Copies X n) := Finset.univ.filter fun w => α⁻¹ ≤ wordProb p n w
  have hpn := iid_prob p (marginal_prob hq hP) n
  have hcard : (T.card : ℝ) ≤ α := by
    have h := calc
      (T.card : ℝ) / α = ∑ _ ∈ T, α⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ w ∈ T, wordProb p n w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w, wordProb p n w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun w _ _ => hpn.1 w
      _ = 1 := hpn.2
    simpa only [one_mul] using (div_le_iff₀ hα).mp h
  have hT : mass (coveringMarginal (wordProb q n) (productConditional P n))
      (fun w => w ∉ T) ≤ eps / 8 := by
    rw [funext (block_marginal q P)]
    have hE : (fun w => w ∉ T) = (fun w => wordProb p n w < α⁻¹) := by
      funext w
      exact propext (by simp [T, not_le])
    rw [hE]
    exact hNX n ((le_max_left _ _).trans hn) hnpos
  have hqn := iid_prob q hq n
  have hPn (w : Copies Y n) := product_prob hP w
  have hmass : 1 - eps / 4 ≤ ∑ x, avg (wordProb q n) (trim T β⁻¹ (productConditional P n) x) := by
    simpa only [show (2 : ℝ) * (eps / 8) = eps / 4 by ring] using
      trim_mass hqn hPn T β⁻¹ hT (hNXY n ((le_max_right _ _).trans hn) hnpos)
  exact finite_covering hqn hPn hM heps hα hβ T hcard hmass
