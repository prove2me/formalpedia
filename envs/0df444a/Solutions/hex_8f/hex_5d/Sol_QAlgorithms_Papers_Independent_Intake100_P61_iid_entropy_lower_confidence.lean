-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.iid_entropy_lower_confidence
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:11:42.578864+00:00
-- url     : https://prove2.me/submissions/b5d65c5f-4414-413f-a614-b651127c943e

import Definitions.hex_7c.hex_4d.Def_QAlgorithms_Papers_Independent_Intake100_P61
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
namespace EntropyProof
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
def w {n : ℕ} (x : Fin n → A) : ℝ := ∏ i, p (x i)
def avg {n : ℕ} (f : (Fin n → A) → ℝ) : ℝ := ∑ x, w p x * f x
def changes {n : ℕ} (f : (Fin n → A) → ℝ) (c : ℝ) : Prop :=
  ∀ i : Fin n, ∀ x y, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c
include hp hm in
lemma oneCoordinate (f : A → ℝ) (c t : ℝ) (hf : ∀ a b, f a - f b ≤ c) :
    ∑ a, p a * exp (t * (f a - ∑ b, p b * f b)) ≤ exp (c^2*t^2/8) := by
  obtain ⟨a,_,lo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let q := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hm,ENNReal.ofReal_one])
  have r (b) : (q b).toReal = p b := ENNReal.toReal_ofReal (hp b)
  have m : AEMeasurable f q.toMeasure := (measurable_of_finite f).aemeasurable
  have h := (hasSubgaussianMGF_of_mem_Icc m (a:=f a) (b:=f a+c)
    (ae_of_all _ fun i => ⟨lo _ (Finset.mem_univ _),by linarith [hf i a]⟩)).mgf_le t
  unfold mgf at h
  rw [PMF.integral_eq_sum,PMF.integral_eq_sum] at h
  simp only [r,smul_eq_mul,add_sub_cancel_left] at h
  refine h.trans_eq (congrArg exp ?_)
  push_cast
  rw [Real.norm_eq_abs]
  ring_nf
  <;> simp [sq_abs, mul_comm]

lemma splitSum {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    avg p f = ∑ x : Fin n → A, w p x * ∑ a, p a * f (Fin.cons a x) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp (fun x => w p x * f x),
    Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change w p (Fin.cons a x) * f (Fin.cons a x) = _
  simp only [w,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

include hp hm in
lemma boundedMGF {n : ℕ} (f : (Fin n → A) → ℝ) (c t : ℝ) (hf : changes f c) :
    avg p (fun x => exp (t * (f x - avg p f))) ≤ exp (n * (c^2*t^2/8)) := by
  induction n with
  | zero => simp [avg,w]
  | succ n ih =>
    let g (x : Fin n → A) := ∑ a, p a * f (Fin.cons a x)
    have hg : changes g c := by
      intro i x y he
      unfold g
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ a, p a * c := by
          apply Finset.sum_le_sum
          intro a _
          rw [← mul_sub]
          apply mul_le_mul_of_nonneg_left _ (hp a)
          apply hf i.succ
          intro j hj
          cases j using Fin.cases with
          | zero => simp
          | succ j => simpa using he j (by intro h; apply hj; rw [h])
        _ = c := by rw [← Finset.sum_mul,hm,one_mul]
    have eq : avg p f = avg p g := splitSum p f
    let b := c^2*t^2/8
    rw [splitSum,eq,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih g hg) (exp_pos b).le)
    unfold avg
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hp _)
    have hx : ∀ a b, f (Fin.cons a x) - f (Fin.cons b x) ≤ c := by
      intro a b
      apply hf 0
      intro j hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (oneCoordinate p hp hm _ c t hx) (exp_pos _).le)
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    change p a * exp (t * (f (Fin.cons a x) - avg p g)) =
      exp (t * (g x - avg p g)) * (p a * exp (t * (f (Fin.cons a x) - g x)))
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring

include hp hm in
lemma mc {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → ℝ)
    (L : ℝ) (hl : 0 < L) (hf : changes f (2 * L / n))
    (e : ℝ) (he : 0 < e) (he' : e < 1) :
    (∑ x, if |f x - avg p f| ≥ √(2 * L^2 * log (2 / e) / n) then w p x else 0) ≤ e := by
  let b := log (2/e)
  have hb : 0 < b := log_pos (by rw [lt_div_iff₀ he]; linarith)
  let r := √(2 * L^2 * b / n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have rr : r^2 = 2 * L^2 * b / n := Real.sq_sqrt (by positivity)
  let t := r * n / L^2
  have ht : 0 ≤ t := by unfold t; positivity
  have tr : t * r = b + b := by
    calc
      _ = r^2 * n / L^2 := by unfold t; ring
      _ = _ := by rw [rr]; field_simp; ring
  have tc : (n:ℝ) * ((2 * L / n)^2 * t^2 / 8) = b := by
    calc
      _ = r^2 * n / (2*L^2) := by unfold t; field_simp; ring
      _ = _ := by rw [rr]; field_simp
  have pq (x : Fin n → A) : 0 ≤ w p x := Finset.prod_nonneg fun i _ => hp _
  apply le_of_mul_le_mul_right _ (exp_pos (t*r))
  refine le_trans ?_ ((add_le_add (boundedMGF p hp hm f _ t hf)
    (boundedMGF p hp hm f _ (-t) hf)).trans_eq ?_)
  · unfold avg
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    change (if r ≤ |f x - avg p f| then w p x else 0) * exp (t*r) ≤
      w p x * exp (t * (f x - avg p f)) + w p x * exp (-t * (f x - avg p f))
    split
    next hx =>
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (pq x)
      rcases le_abs.mp hx with h|h
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)) (exp_pos _).le
      · apply le_add_of_nonneg_of_le (exp_pos _).le
        rw [neg_mul,← mul_neg]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
    next => rw [zero_mul]; have := pq x; positivity
  · rw [neg_sq,tc,tr,Real.exp_add,← mul_assoc,show e * exp b = 2 by
      unfold b; rw [Real.exp_log (by positivity)]; field_simp]
    ring

open QAlgorithms.Papers.Independent.Intake100.P61
open QAlgorithms.Papers.Independent.Advance50.P30 (empiricalFrequency)
attribute [local instance] Classical.propDecidable Classical.decEq
def gain (k : ℕ) : ℝ := (k+1:ℝ) * log (k+1) - (k:ℝ) * log k

lemma gainBound {k n : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    0 ≤ gain k ∧ gain k ≤ 2 * log n := by
  have h0 : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  by_cases e : k = 0
  · simp [gain,e,h0.le]
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h' : (0:ℝ) < k := by linarith
  have h1 : log k ≤ log (k+1) := log_le_log h' (by linarith)
  have h2 : log (k+1) ≤ log n := log_le_log (by positivity) (by exact_mod_cast hk)
  constructor
  · unfold gain
    nlinarith [log_nonneg h]
  by_cases f : n = 2
  · have g : k = 1 := by omega
    norm_num [gain,f,g]
  have h3 : 1 ≤ log n := by
    have m : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    exact le_trans (by linarith [log_three_gt_d9]) (log_le_log (by norm_num : (0:ℝ) < 3) m)
  have h4 := log_le_sub_one_of_pos (show (0:ℝ) < (k+1:ℝ)/k by positivity)
  rw [Real.log_div (by positivity) h'.ne'] at h4
  have h5 := mul_le_mul_of_nonneg_right h4 h'.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h'.ne'] at h5
  unfold gain
  linarith

def term (n k : ℕ) : ℝ := ((k:ℝ)/n) * logb 2 ((k:ℝ)/n)
lemma termEq (n k : ℕ) (hn : 0 < n) :
    term n k = ((k:ℝ)*log k - k*log n)/(n*log 2) := by
  by_cases h : k = 0
  · simp [term,h]
  unfold term Real.logb
  rw [Real.log_div (by positivity) (by positivity)]
  ring
lemma increment (n k : ℕ) (hn : 0 < n) :
    term n (k+1) - term n k = (gain k - log n)/(n*log 2) := by
  rw [termEq _ _ hn,termEq _ _ hn]
  unfold gain
  push_cast
  ring

variable {d n : ℕ}
abbrev Alphabet (d : ℕ) := Fin (2 ^ d)
def counts (i : Fin n) (x : Fin n → Alphabet d) (a : Alphabet d) :=
  ((Finset.univ.erase i).filter (fun j => x j = a)).card
lemma shorten (i : Fin n) (x : Fin n → Alphabet d) (a : Alphabet d) :
    counts i x a < n := by
  refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  have := i.isLt
  omega

lemma canonicalFreq {W : Type} [Fintype W] [DecidableEq W] (x : Fin n → W) (a : W) :
    empiricalFrequency x a = (((Finset.univ.filter fun j => x j = a).card : ℕ) : ℝ) / n := by
  unfold empiricalFrequency
  congr 3
  ext i
  simp
lemma deletion (i : Fin n) (x : Fin n → Alphabet d) :
    empiricalEntropy x = -(∑ a, term n (counts i x a)) -
      (gain (counts i x (x i)) - log n)/(n*log 2) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h (a : Alphabet d) :
      empiricalFrequency x a * logb 2 (empiricalFrequency x a) =
      term n (counts i x a) +
        if a = x i then (gain (counts i x a) - log n)/(n*log 2) else 0 := by
    have e : (Finset.univ.filter fun j => x j = a).card =
        counts i x a + if x i = a then 1 else 0 := by
      unfold counts
      simp only [Finset.card_filter]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    rw [canonicalFreq,e]
    by_cases m : a = x i
    · rw [if_pos m,if_pos m.symm,← increment _ _ hn]
      change term n (counts i x a + 1) = _
      ring
    · rw [if_neg m,if_neg (Ne.symm m),Nat.add_zero,add_zero]
      rfl
  unfold empiricalEntropy
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  ring

lemma oscillation (d n : ℕ) (hn : 2 ≤ n) :
    changes (empiricalEntropy (d:=d) (n:=n)) (2 * logb 2 n / n) := by
  intro i x y he
  have eq : counts i x = counts i y := by
    funext a
    unfold counts
    congr 1
    exact Finset.filter_congr fun j hj => by rw [he j (Finset.mem_erase.mp hj).1]
  rw [deletion i x,deletion i y,eq]
  have u := (gainBound hn (shorten i y (x i))).1
  have v := (gainBound hn (shorten i y (y i))).2
  have l : 0 < log 2 := by linarith [log_two_gt_d9]
  have n0 : (0:ℝ) < n := by positivity
  unfold Real.logb
  field_simp
  linarith

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
include hm in
lemma marginal [DecidableEq A] (i : Fin n) (a : A) :
    ∑ x : Fin n → A, w p x * (if x i = a then 1 else 0) = p a := by
  let f (j : Fin n) (b : A) := p b * (if j = i then (if b = a then (1:ℝ) else 0) else 1)
  have g (j) : ∑ b, f j b = if j = i then p a else 1 := by
    by_cases e : j = i <;> simp [f,e,hm]
  calc
    _ = ∑ x : Fin n → A, ∏ j, f j (x j) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true,w]
    _ = _ := by rw [← Fintype.prod_sum f]; simp [g]

variable (q : Alphabet d → ℝ)
lemma freqMean (hn : 0 < n) (hq : ∑ a, q a = 1) (a : Alphabet d) :
    ∑ x : Fin n → Alphabet d, w q x * empiricalFrequency x a = q a := by
  simp only [canonicalFreq,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [marginal q hq _ a]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma bias (hn : 0 < n) (hp : ∀ a, 0 ≤ q a) (hm : ∑ a, q a = 1) :
    avg q (empiricalEntropy (d:=d) (n:=n)) ≤ -∑ a, q a * logb 2 (q a) := by
  have h0 (x : Fin n → Alphabet d) : 0 ≤ w q x := Finset.prod_nonneg fun i _ => hp _
  have h1 : ∑ x : Fin n → Alphabet d, w q x = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun _ : Fin n => q)]
    simp [hm]
  unfold avg empiricalEntropy
  simp only [mul_neg,Finset.mul_sum,Finset.sum_neg_distrib,neg_le_neg_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have hj := Real.convexOn_mul_log.map_sum_le (p:=fun x => empiricalFrequency x a)
    (fun i _ => h0 i) h1 (by intro x _; change 0 ≤ empiricalFrequency x a; unfold empiricalFrequency; positivity)
  simp only [smul_eq_mul,freqMean q hn hm] at hj
  simp only [Real.logb,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right hj (log_nonneg (by norm_num : (1:ℝ) ≤ 2))

end EntropyProof
open EntropyProof QAlgorithms.Papers.Independent.Intake100.P61
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution
    (d n : ℕ) (hn : 2 ≤ n) (p : Fin (2 ^ d) → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hmass : ∑ a, p a = 1)
    (epsilon : ℝ) (heps : 0 < epsilon) (heps1 : epsilon < 1) :
    iidWordProbability p n (fun word =>
      (-∑ a, p a * Real.logb 2 (p a)) ≤ empiricalEntropy word -
        Real.sqrt (2 * (Real.logb 2 n) ^ 2 * Real.log (2 / epsilon) / n)) ≤ epsilon := by
  have h : 0 < logb 2 n := div_pos (log_pos (by exact_mod_cast (show 1 < n by omega)))
    (log_pos (by norm_num : (1:ℝ) < 2))
  have b := bias p (show 0 < n by omega) hp hmass
  apply le_trans _ (mc p hp hmass (by omega) _ _ h (oscillation d n hn) epsilon heps heps1)
  unfold iidWordProbability
  apply Finset.sum_le_sum
  intro x _
  split
  next hx =>
    rw [if_pos (by apply le_trans _ (le_abs_self _); linarith)]
    exact le_rfl
  next => split
          · exact Finset.prod_nonneg fun i _ => hp _
          · exact le_rfl

end
