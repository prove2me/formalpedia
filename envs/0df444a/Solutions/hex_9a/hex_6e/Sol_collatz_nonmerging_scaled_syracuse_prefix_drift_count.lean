-- Prove2me | solution 1 for collatz_nonmerging_scaled_syracuse_prefix_drift_count
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:07:19.312994+00:00
-- url     : https://prove2.me/submissions/a14ed323-1443-4590-bc10-b685df9adba2

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic
import Theorems.hex_9e.hex_e8.Thm_collatz_reaches_syracuse_iterate
import Theorems.hex_e4.hex_3c.Thm_syracuse_coprime_distinct_prefix_exact_valuation_budget
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem bern (u : ℚ) (hu : 0 ≤ u) (m : ℕ) (hm : (m : ℚ) ≤ u) :
    (u + 1)^m * (u - m) ≤ u^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : (m : ℚ) ≤ u := by push_cast at hm; linarith
    have h := ih hm'
    push_cast
    rw [pow_succ (u+1), pow_succ u (m+1)]
    calc
      (u+1)^m*(u+1)*(u-((m:ℚ)+1)) ≤ (u+1)^m*(u*(u-m)) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℚ) m]
      _ ≤ u^(m+1)*u := by
        have g := mul_le_mul_of_nonneg_right h hu
        linarith only [g]

private def corr (x : ℚ) : ℚ := (3*x+1)/(3*x)

private theorem block (x : ℚ) (hx : 6 < x) :
    (corr x * corr (x+2)) ^ 9 * (x-6) ≤ x := by
  have hu : 0 < 3*x := by linarith
  have hu' : 0 < 3*(x+2) := by linarith
  have hmon : corr (x+2) ≤ corr x := by
    unfold corr
    apply (div_le_div_iff₀ hu' hu).2
    nlinarith
  have hc : 0 ≤ corr x := by unfold corr; exact div_nonneg (by linarith) (by linarith)
  have hc' : 0 ≤ corr (x+2) := by unfold corr; exact div_nonneg (by linarith) (by linarith)
  have h1 : (corr x*corr (x+2))^9 ≤ (corr x*corr x)^9 :=
    pow_le_pow_left₀ (mul_nonneg hc hc') (mul_le_mul_of_nonneg_left hmon hc) 9
  have h2 : (corr x*corr x)^9 = corr x^18 := by ring
  rw [h2] at h1
  refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
  unfold corr
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hu 18)]
  have b := bern (3*x) hu.le 18 (by norm_num; linarith)
  norm_num at b
  rw [show (19 : ℕ) = 18+1 by decide, pow_succ (3*x) 18] at b
  linarith only [b]

private def corrProd (B k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, corr ((B + 6*(i/2) + 2*(i%2) : ℕ) : ℚ)

private theorem even_prod (B : ℕ) (hB : 7 ≤ B) (l : ℕ) :
    corrProd B (2*l)^9 * ((B : ℚ)-6) ≤ (B : ℚ)-6+6*l := by
  induction l with
  | zero => simp [corrProd]
  | succ l ih =>
    let x : ℚ := B+6*(l:ℚ)
    have hx : 6 < x := by
      have h7 : (7:ℚ) ≤ B := by exact_mod_cast hB
      dsimp [x]; linarith [Nat.cast_nonneg (α := ℚ) l]
    have eqn : corrProd B (2*(l+1)) = corrProd B (2*l) * (corr x * corr (x+2)) := by
      have h0 : 2*(l+1) = (2*l+1)+1 := by omega
      simp only [corrProd, h0, Finset.prod_range_succ]
      have h1 : (2*l+1)/2=l := by omega
      have h2 : (2*l)/2=l := by omega
      have h3 : (2*l+1)%2=1 := by omega
      have h4 : (2*l)%2=0 := by omega
      simp [h1,h2,h3,h4,x, mul_assoc]
    rw [eqn, mul_pow]
    have hc : 0 ≤ (corr x * corr (x+2))^9 := by
      apply pow_nonneg
      apply mul_nonneg <;> unfold corr <;> apply div_nonneg <;> linarith
    have hmul := mul_le_mul_of_nonneg_right ih hc
    have hstep := block x hx
    have target : (corr x*corr (x+2))^9*(x-6) ≤ (B:ℚ)-6+6*(l+1) := by
      simpa [x] using (by calc
        (corr x*corr (x+2))^9*(x-6) ≤ x := hstep
        _ = (B:ℚ)-6+6*(l+1) := by dsimp [x]; ring)
    push_cast
    dsimp [x] at hmul target ⊢
    linarith only [hmul,target]

private theorem all_prod (B : ℕ) (hB : 7 ≤ B) (k : ℕ) :
    corrProd B k^9 * ((B:ℚ)-6) ≤ (B:ℚ)-6+6*((((k+1)/2):ℕ):ℚ) := by
  have hbq : (7:ℚ) ≤ B := by exact_mod_cast hB
  have h := even_prod B hB ((k+1)/2)
  have cases : 2*((k+1)/2) = k ∨ 2*((k+1)/2) = k+1 := by omega
  rcases cases with he|ho
  · rwa [he] at h
  · rw [ho] at h
    let q : ℚ := (B+6*(k/2)+2*(k%2):ℕ)
    have hq : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < B+6*(k/2)+2*(k%2))
    have c1 : 1 ≤ corr q := by
      unfold corr
      apply (le_div_iff₀ (by linarith)).2
      linarith
    have cp : 0 ≤ corrProd B k := by
      have hpos : ∀ j : ℕ, 0 ≤ corrProd B j := by
        intro j
        induction j with
        | zero => simp [corrProd]
        | succ i hi =>
          unfold corrProd at hi ⊢
          rw [Finset.prod_range_succ]
          apply mul_nonneg hi
          unfold corr
          apply div_nonneg <;> positivity
      exact hpos k
    have eqn : corrProd B (k+1) = corrProd B k * corr q := by simp [corrProd,q,Finset.prod_range_succ]
    rw [eqn] at h
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    apply pow_le_pow_left₀ cp
    simpa using mul_le_mul_of_nonneg_left c1 cp

private def denom (B k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (B+6*(i/2)+2*(i%2))

private def numer (B k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (3*(B+6*(i/2)+2*(i%2))+1)

private theorem multiply_out (B k : ℕ) (hB : 0 < B) :
    ((3:ℚ)^k * corrProd B k) * (denom B k : ℚ) = (numer B k : ℚ) := by
  induction k with
  | zero => simp [corrProd,denom,numer]
  | succ k ih =>
    let w := (B+6*(k/2)+2*(k%2):ℕ)
    have hw : 0 < (w:ℚ) := by exact_mod_cast (by dsimp [w]; omega : 0<w)
    have hcorr : corr w * (3*(w:ℚ)) = 3*w+1 := by
      apply div_mul_cancel₀
      linarith
    have hf : corrProd B (k+1) = corrProd B k * corr w := by simp [corrProd,w,Finset.prod_range_succ]
    have hd : denom B (k+1) = denom B k * w := by simp [denom,w,Finset.prod_range_succ]
    have hn : numer B (k+1) = numer B k * (3*w+1) := by simp [numer,w,Finset.prod_range_succ]
    rw [hf,hd,hn,pow_succ, Nat.cast_mul (denom B k) w, Nat.cast_mul (numer B k) (3*w+1), Nat.cast_add (3*w) 1, Nat.cast_mul 3 w]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    calc
      _ = (3^k*corrProd B k*(denom B k:ℚ)) * (corr w * (3*w)) := by ring
      _ = _ := by rw [ih,hcorr]

private theorem integral_budget
    (A y B k : ℕ) (hB : 7 ≤ B) (hbudget : A * denom B k ≤ y * numer B k) :
    A^9*(B-6) ≤ (3^k*y)^9*(B-6+6*((k+1)/2)) := by
  have hbq : (7:ℚ) ≤ B := by exact_mod_cast hB
  have hd : 0 < denom B k := by
    have hpos : ∀ j : ℕ, 0 < denom B j := by
      intro j
      induction j with
      | zero => simp [denom]
      | succ i hi =>
        unfold denom at hi ⊢
        rw [Finset.prod_range_succ]
        exact Nat.mul_pos hi (by omega)
    exact hpos k
  have hdq : 0 < (denom B k:ℚ) := by exact_mod_cast hd
  have raw : (A:ℚ)*(denom B k:ℚ) ≤ (y:ℚ)*(numer B k:ℚ) := by exact_mod_cast hbudget
  rw [← multiply_out B k (by omega)] at raw
  have bound : (A:ℚ) ≤ (3^k*y)*corrProd B k := by
    apply (le_of_mul_le_mul_right _ hdq)
    linarith only [raw]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℚ) A) bound 9
  rw [mul_pow] at raised
  have G := mul_le_mul_of_nonneg_right raised (by linarith : (0:ℚ) ≤ B-6)
  have gg := mul_le_mul_of_nonneg_left (all_prod B hB k) (by positivity : (0:ℚ) ≤ (3^k*(y:ℚ))^9)
  have answer : (A:ℚ)^9*(B-6) ≤ (3^k*(y:ℚ))^9*((B:ℚ)-6+6*((((k+1)/2):ℕ):ℚ)) := by
    linarith only [G,gg]
  exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 6≤B), Nat.cast_ofNat] using answer :
    (A:ℚ)^9*((B-6 : ℕ):ℚ) ≤ (3^k*(y:ℚ))^9*(((B-6 : ℕ):ℚ)+6*((((k+1)/2):ℕ):ℚ)))

private theorem prefix_budget (y B k : ℕ) (hB : 7 ≤ B) (hodd : y % 2 = 1)
    (hthree : ¬ 3 ∣ y)
    (hfloor : ∀ i < k, B ≤ syracuseStep^[i] y)
    (hinj : Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i < k}) :
    (2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2) *
      syracuseStep^[k] y)^9*(B-6) ≤
      (3^k*y)^9*(B-6+6*((k+1)/2)) := by
  simpa only [mul_comm (3^k) y] using
    integral_budget (2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2) *
      syracuseStep^[k] y) y B k hB
      (syracuse_coprime_distinct_prefix_exact_valuation_budget y B k (by omega) hodd hthree hfloor hinj)
private theorem count_budget (y B L q : ℕ) (hq : 0 < q) (hB : 7 ≤ B) (hL : 0 < L)
    (hodd : y%2=1) (hthree : ¬ 3 ∣ y)
    (hfloor : ∀ i < L, B ≤ syracuseStep^[i] y)
    (hinj : Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i < L}) :
    let count := ((Finset.range L).filter fun k =>
      3^k ≤ q * 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
    (B-4+3*count)^9*(B-6) ≤ (q*y)^9*(B-6+6*((L+1)/2)) := by
  classical
  let X (i : ℕ) := syracuseStep^[i] y
  let K (k : ℕ) := (Finset.range k).sum fun i => (3*X i+1).factorization 2
  let E := (Finset.range L).filter fun k => (3:ℕ)^k ≤ q * 2^(K k)
  change (B-4+3*E.card)^9*(B-6) ≤ _
  have mem (i : ℕ) (hi : i∈E) : i<L ∧ (3:ℕ)^i ≤ q * 2^(K i) := by
    simpa [E] using hi
  have hE : E.Nonempty := ⟨0, by simp [E,K,hL,Nat.one_le_iff_ne_zero,hq.ne']⟩
  obtain ⟨j,hj,hmax⟩ := E.exists_max_image X hE
  obtain ⟨hjL,hgain⟩ := mem j hj
  have coprime (i : ℕ) : X i % 2 = 1 ∧ X i % 3 ≠ 0 := by
    cases i with
    | zero => simpa [X, Nat.dvd_iff_mod_eq_zero] using And.intro hodd hthree
    | succ i =>
        have hstep : X (i+1) = syracuseStep (X i) := Function.iterate_succ_apply' _ _ _
        rw [hstep]
        constructor
        · have hnot : ¬ 2 ∣ syracuseStep (X i) :=
            Nat.not_dvd_ordCompl Nat.prime_two (by omega)
          omega
        · intro hmod
          have hdiv : 3 ∣ syracuseStep (X i) := Nat.dvd_of_mod_eq_zero hmod
          have hd := dvd_trans hdiv (Nat.ordCompl_dvd (3*X i+1) 2)
          omega
  have hcount : E.card ≤ X j / 3 - B / 3 + 1 := by
    have hin : Set.MapsTo (fun i => X i / 3 - B / 3) (↑E : Set ℕ)
        (↑(Finset.range (X j / 3 - B / 3 + 1)) : Set ℕ) := by
      intro i hi
      apply Finset.mem_range.mpr
      change X i / 3 - B / 3 < X j / 3 - B / 3 + 1
      have htop := hmax i hi
      omega
    have hinj' : Set.InjOn (fun i => X i / 3 - B / 3) (↑E : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (mem a ha).1
      have hb' := (mem b hb).1
      have xa : B ≤ X a := hfloor a ha'
      have xb : B ≤ X b := hfloor b hb'
      apply hinj ha' hb'
      change X a = X b
      change X a / 3 - B / 3 = X b / 3 - B / 3 at hab
      obtain ⟨hoa, hta⟩ := coprime a
      obtain ⟨hob, htb⟩ := coprime b
      omega
    simpa using Finset.card_le_card_of_injOn _ hin hinj'
  have hfloorj : ∀ i < j, B ≤ syracuseStep^[i] y := fun i hi => hfloor i (by omega)
  have hinjj : Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i < j} := by
    apply hinj.mono
    intro i hi
    change i<j at hi
    change i<L
    omega
  have raw := prefix_budget y B j hB hodd hthree hfloorj hinjj
  change (2^K j * X j)^9*(B-6) ≤ (3^j*y)^9*(B-6+6*((j+1)/2)) at raw
  rw [mul_pow, mul_pow] at raw
  have reduced : (X j)^9*(B-6) ≤ (q*y)^9*(B-6+6*((j+1)/2)) := by
    apply Nat.le_of_mul_le_mul_left (c := (3^j)^9) _ (by positivity)
    calc
      (3^j)^9 * ((X j)^9 * (B-6)) ≤ (q * 2^K j)^9 * ((X j)^9 * (B-6)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hgain 9)
      _ ≤ _ := by
        have scaled := Nat.mul_le_mul_left (q^9) raw
        simpa only [mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using scaled
  have xj : B ≤ X j := hfloor j hjL
  have hjThree := (coprime j).2
  calc
    (B-4+3*E.card)^9*(B-6) ≤ (X j)^9*(B-6) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 9)
    _ ≤ _ := reduced.trans (Nat.mul_le_mul_left _ (by omega))

theorem solution (n s L q : ℕ) (hq : 0 < q) (hn : 7 ≤ n) (hodd : ¬ Even n)
    (hno : ¬ ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k)
    (hL : 0 < L)
    (hinj : let y := syracuseStep^[s+1] n
      Set.InjOn (fun i : ℕ => syracuseStep^[i] y) {i | i < L}) :
    let y := syracuseStep^[s+1] n
    let count := ((Finset.range L).filter fun k =>
      3^k ≤ q * 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
    (n-4+3*count)^9*(n-6) ≤ (q*y)^9*(n-6+6*((L+1)/2)) := by
  let y := syracuseStep^[s+1] n
  have hys : y = syracuseStep (syracuseStep^[s] n) := Function.iterate_succ_apply' _ _ _
  have pos (i : ℕ) : 0 < syracuseStep^[i] n := by
    cases i with
    | zero => simpa using (show 0<n by omega)
    | succ t =>
      rw [Function.iterate_succ_apply']
      apply Nat.ordCompl_pos
      omega
  have yodd : y%2 = 1 := by
    rw [hys]
    have notEven : ¬ 2 ∣ syracuseStep (syracuseStep^[s] n) :=
      Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega
  have ythree : ¬ 3 ∣ y := by
    intro bad
    rw [hys] at bad
    have dvd := dvd_trans bad (Nat.ordCompl_dvd (3*syracuseStep^[s] n+1) 2)
    omega
  have stays (i : ℕ) : n ≤ syracuseStep^[i] y := by
    have step : syracuseStep^[i+(s+1)] n = syracuseStep^[i] y := Function.iterate_add_apply _ _ _ _
    obtain ⟨a,ha⟩ := collatz_reaches_syracuse_iterate n hodd (i+(s+1))
    by_contra! hlt
    exact hno ⟨syracuseStep^[i] y,a,0,step ▸ pos _,hlt,ha.trans step⟩
  exact count_budget y n L q hq hn hL yodd ythree (fun i _ => stays i) hinj
