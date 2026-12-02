-- Prove2me | solution 1 for ReusablePricing.DPCB.lemma_EC4
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:23:34.798928+00:00
-- url     : https://prove2.me/submissions/9bec83fa-d5e6-4275-a790-2d47acad2245

import Mathlib
import Definitions.hex_ad.hex_0f.Def_ReusablePricing_DPCB_Events

open Finset

namespace EC4Binom

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]

/-- `f` depends on a tuple only through its coordinates `< j`. -/
def Causal {n : ℕ} (j : ℕ) {γ : Type} (f : (Fin n → α) → γ) : Prop :=
  ∀ ω ω' : Fin n → α, (∀ i : Fin n, i.val < j → ω i = ω' i) → f ω = f ω'

lemma snoc_agree {n : ℕ} (ω ω' : Fin n → α) (a b : α) (j : ℕ) (hj : j ≤ n)
    (h : ∀ i : Fin n, i.val < j → ω i = ω' i) :
    ∀ i : Fin (n + 1), i.val < j →
      Fin.snoc (α := fun _ => α) ω a i = Fin.snoc (α := fun _ => α) ω' b i := by
  intro i hi
  have hin : i.val < n := lt_of_lt_of_le hi hj
  have : i = Fin.castSucc ⟨i.val, hin⟩ := Fin.ext rfl
  rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
  exact h _ hi

lemma sum_snoc {n : ℕ} (H : (Fin (n + 1) → α) → ℝ) :
    ∑ ω, H ω = ∑ ω' : Fin n → α, ∑ a : α, H (Fin.snoc ω' a) := by
  rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- Binomial expectation, defined by peeling one Bernoulli trial at a time. -/
noncomputable def Eb (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, G => G 0
  | k + 1, G => Eb p k (fun c => p * G (c + 1) + (1 - p) * G c)

/-- Under a causal product kernel whose coordinates in `J` are i.i.d. with law `π`, the number of
`J`-coordinates satisfying `A` is binomial. -/
theorem binom_law : ∀ (n : ℕ) (q : Fin n → (Fin n → α) → α → ℝ),
    (∀ j : Fin n, Causal j.val (q j)) → (∀ j ω, ∑ a, q j ω a = 1) →
    ∀ (J : Fin n → Bool) (π : α → ℝ) (A : α → Bool), (∑ a, π a = 1) →
    (∀ j, J j = true → ∀ ω, q j ω = π) →
    ∀ G : ℕ → ℝ,
    ∑ ω, (∏ j, q j ω (ω j)) * G (∑ j, if J j && A (ω j) then 1 else 0) =
      Eb (∑ a, if A a then π a else 0) (∑ j, if J j then 1 else 0) G := by
  intro n
  induction n with
  | zero =>
    intro q _ _ J π A _ _ G
    simp [Eb]
  | succ n ih =>
    intro q hc h1 J π A hπ hJ G
    set q' : Fin n → (Fin n → α) → α → ℝ := fun j ω' => q (Fin.castSucc j) (Fin.snoc ω' default)
    have hq'c : ∀ j : Fin n, Causal j.val (q' j) := by
      intro j ω ω' h
      exact hc _ _ _ (snoc_agree ω ω' default default j.val (le_of_lt j.isLt) h)
    have hq'1 : ∀ j ω, ∑ a, q' j ω a = 1 := fun j ω => h1 _ _
    set J' : Fin n → Bool := fun j => J (Fin.castSucc j)
    have hJ' : ∀ j, J' j = true → ∀ ω, q' j ω = π := fun j hj ω => hJ _ hj _
    rw [sum_snoc]
    have hr : ∀ ω' a, q (Fin.last n) (Fin.snoc ω' a) = q (Fin.last n) (Fin.snoc ω' default) :=
      fun ω' a => hc _ _ _ (snoc_agree ω' ω' a default n le_rfl (fun _ _ => rfl))
    have hs : ∀ ω' a (j : Fin n), q (Fin.castSucc j) (Fin.snoc ω' a) = q' j ω' :=
      fun ω' a j => hc _ _ _ (snoc_agree ω' ω' a default j.val (le_of_lt j.isLt) (fun _ _ => rfl))
    have hcnt : ∀ ω' (a : α), (∑ j : Fin (n+1), if J j && A ((Fin.snoc ω' a : Fin (n+1) → α) j)
        then (1:ℕ) else 0) = (∑ j : Fin n, if J' j && A (ω' j) then 1 else 0) +
          (if J (Fin.last n) && A a then 1 else 0) := by
      intro ω' a
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, J']
    have hcard : (∑ j : Fin (n+1), if J j then (1:ℕ) else 0) =
        (∑ j : Fin n, if J' j then 1 else 0) + (if J (Fin.last n) then 1 else 0) := by
      rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hs, hcnt, hcard]
    by_cases hL : J (Fin.last n) = true
    · have hπL : ∀ ω', q (Fin.last n) (Fin.snoc ω' default) = π := fun ω' => hJ _ hL _
      simp only [hL, Bool.true_and, if_true]
      set pA := ∑ a, if A a then π a else 0
      have key : ∀ ω', ∑ a, (∏ j, q' j ω' (ω' j)) * q (Fin.last n) (Fin.snoc ω' a) a *
          G ((∑ j : Fin n, if J' j && A (ω' j) then 1 else 0) + if A a then 1 else 0) =
          (∏ j, q' j ω' (ω' j)) * (fun c => pA * G (c + 1) + (1 - pA) * G c)
            (∑ j : Fin n, if J' j && A (ω' j) then 1 else 0) := by
        intro ω'
        simp_rw [hr ω', hπL ω']
        set c := (∑ j : Fin n, if J' j && A (ω' j) then 1 else 0)
        have e1 : ∀ a, π a * G (c + if A a then 1 else 0) =
            (if A a then π a else 0) * G (c + 1) + (π a - if A a then π a else 0) * G c := by
          intro a; cases A a <;> simp
        have e2 : ∑ a, (π a - if A a then π a else 0) = 1 - pA := by
          rw [Finset.sum_sub_distrib, hπ]
        have e3 : ∑ a, (∏ j, q' j ω' (ω' j)) * π a * G (c + if A a then 1 else 0) =
            (∏ j, q' j ω' (ω' j)) * ∑ a, π a * G (c + if A a then 1 else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
        rw [e3, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, e2]
      simp_rw [key]
      exact ih q' hq'c hq'1 J' π A hπ hJ' (fun c => pA * G (c + 1) + (1 - pA) * G c)
    · have hL' : J (Fin.last n) = false := by simpa using hL
      simp only [hL', Bool.false_and]
      simp only [Bool.false_eq_true, if_false, add_zero]
      have key : ∀ ω', ∑ a, (∏ j, q' j ω' (ω' j)) * q (Fin.last n) (Fin.snoc ω' a) a *
          G (∑ j : Fin n, if J' j && A (ω' j) then 1 else 0) =
          (∏ j, q' j ω' (ω' j)) * G (∑ j : Fin n, if J' j && A (ω' j) then 1 else 0) := by
        intro ω'
        simp_rw [hr ω']
        rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
      simp_rw [key]
      exact ih q' hq'c hq'1 J' π A hπ hJ' G


theorem Eb_eq (p : ℝ) : ∀ (k : ℕ) (G : ℕ → ℝ),
    Eb p k G = ∑ i ∈ range (k + 1), (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) * G i := by
  intro k
  induction k with
  | zero => intro G; simp [Eb]
  | succ k ih =>
    intro G
    show Eb p k (fun c => p * G (c + 1) + (1 - p) * G c) = _
    rw [ih]
    -- RHS: split off i = 0 and use Pascal
    rw [Finset.sum_range_succ' _ (k + 1)]
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
    rw [Finset.sum_add_distrib]
    have hB : ∑ i ∈ range (k + 1), (k.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (k + 1 - (i + 1)) * G (i + 1)
        + (((k + 1).choose 0 : ℕ) : ℝ) * p ^ 0 * (1 - p) ^ (k + 1 - 0) * G 0
        = ∑ i ∈ range (k + 1), (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i) * G i := by
      have h := Finset.sum_range_succ' (fun i => (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i) * G i) (k + 1)
      rw [Finset.sum_range_succ, Nat.choose_succ_self] at h
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      rw [h]; simp
    rw [add_assoc, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e1 : k + 1 - (i + 1) = k - i := by omega
    have e2 : k + 1 - i = k - i + 1 := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring

end EC4Binom

namespace ReusablePricing.DPCB
open General

namespace EC4Counter

lemma ratesUpTo_eq (P : General) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ) (β : Fin P.K → ℕ → ℕ)
    (ω : P.Path) : ∀ t s, 1 ≤ s → s ≤ t → P.ratesUpTo nl m ε β ω t s = P.rate nl m ε β s ω := by
  intro t
  induction t with
  | zero => intro s h1 h2; omega
  | succ t ih =>
    intro s h1 h2
    by_cases hs : s = t + 1
    · subst hs; rfl
    · simp only [General.ratesUpTo, if_neg hs]
      exact ih s h1 (by omega)

lemma rate_step (P : General) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ) (β : Fin P.K → ℕ → ℕ)
    (ω : P.Path) (t : ℕ) (ht : 1 ≤ t) :
    P.rate nl m ε β t ω = P.stepRate nl m ε β (fun s => P.rate nl m ε β s ω) t ω := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h1 : P.rate nl m ε β (t' + 1) ω =
      P.stepRate nl m ε β (P.ratesUpTo nl m ε β ω t') (t' + 1) ω := by
    simp [General.rate, General.ratesUpTo]
  rw [h1]
  have hE : ∀ k, P.prevErrWith β (P.ratesUpTo nl m ε β ω t') (t' + 1) ω k =
      P.prevErrWith β (fun s => P.rate nl m ε β s ω) (t' + 1) ω k := by
    intro k
    unfold General.prevErrWith
    refine Finset.sum_congr rfl (fun s hs => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rw [ratesUpTo_eq P nl m ε β ω t' s hs.1.1 (by omega)]
  funext k
  unfold General.stepRate
  rw [hE]


section paths
variable (P : General) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ) (β : Fin P.K → ℕ → ℕ)

/-- the kernel of period `j+1` -/
noncomputable def qk (j : Fin P.T) (ω : P.Path) (a : Option (Fin P.K)) : ℝ :=
  P.outcomeProb (P.rate nl m ε β (j.val + 1) ω) a

lemma outcome_fin (j : Fin P.T) (ω : P.Path) : P.outcome (j.val + 1) ω = ω j := by
  unfold General.outcome
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1

lemma pathProb_eq (ω : P.Path) :
    P.pathProb nl m ε β ω = ∏ j : Fin P.T, qk P nl m ε β j ω (ω j) := by
  unfold General.pathProb qk
  set F : ℕ → ℝ := fun t => P.outcomeProb (P.rate nl m ε β t ω) (P.outcome t ω)
  have hj : ∀ j : Fin P.T, P.outcomeProb (P.rate nl m ε β (j.val + 1) ω) (ω j) = F (j.val + 1) := by
    intro j; simp only [F]; rw [outcome_fin]
  rw [Finset.prod_congr rfl (fun j _ => hj j), Fin.prod_univ_eq_prod_range (fun j => F (j + 1)),
    Finset.range_eq_Ico, Finset.prod_Ico_add' F 0 P.T 1]
  congr 1

lemma sum_outcomeProb (x : Fin P.K → ℝ) : ∑ a, P.outcomeProb x a = 1 := by
  rw [Fintype.sum_option]; simp [General.outcomeProb]

lemma D_congr (t : ℕ) (ω ω' : P.Path) (h : ∀ i : Fin P.T, i.val + 1 < t → ω i = ω' i)
    (v : ℕ) (hv : v < t) : P.D v ω = P.D v ω' := by
  unfold General.D General.outcome
  by_cases hb : 1 ≤ v ∧ v ≤ P.T
  · rw [dif_pos hb, dif_pos hb, h ⟨v - 1, by omega⟩ (by simp; omega)]
  · rw [dif_neg hb, dif_neg hb]

lemma stepRate_congr (prev : ℕ → Fin P.K → ℝ) (t : ℕ) (ω ω' : P.Path)
    (h : ∀ v, v < t → P.D v ω = P.D v ω') :
    P.stepRate nl m ε β prev t ω = P.stepRate nl m ε β prev t ω' := by
  have hC : ∀ s i, P.Ctil t s ω i = P.Ctil t s ω' i := by
    intro s i
    unfold General.Ctil
    congr 1
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun v hv => ?_))
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    rw [h v (by omega)]
  have hE : ∀ k, P.prevErrWith β prev t ω k = P.prevErrWith β prev t ω' k := by
    intro k
    unfold General.prevErrWith
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    rw [h v (by omega)]
  funext k
  unfold General.stepRate
  simp only [hC, hE]

lemma ratesUpTo_congr : ∀ (t : ℕ) (ω ω' : P.Path),
    (∀ i : Fin P.T, i.val + 1 < t → ω i = ω' i) →
    P.ratesUpTo nl m ε β ω t = P.ratesUpTo nl m ε β ω' t := by
  intro t
  induction t with
  | zero => intro ω ω' _; rfl
  | succ t ih =>
    intro ω ω' h
    have h' : ∀ i : Fin P.T, i.val + 1 < t → ω i = ω' i := fun i hi => h i (by omega)
    funext s
    simp only [General.ratesUpTo]
    rw [ih ω ω' h']
    split_ifs
    · exact stepRate_congr P nl m ε β _ (t + 1) ω ω'
        (fun v hv => D_congr P (t + 1) ω ω' h v hv)
    · rfl

lemma rate_congr (t : ℕ) (ω ω' : P.Path) (h : ∀ i : Fin P.T, i.val + 1 < t → ω i = ω' i) :
    P.rate nl m ε β t ω = P.rate nl m ε β t ω' := by
  unfold General.rate
  rw [ratesUpTo_congr P nl m ε β t ω ω' h]

lemma qk_causal (j : Fin P.T) : EC4Binom.Causal j.val (qk P nl m ε β j) := by
  intro ω ω' h
  funext a
  unfold qk
  rw [rate_congr P nl m ε β (j.val + 1) ω ω' (fun i hi => h i (by omega))]

end paths

noncomputable def lD (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ 16 then 3/4 else if t ≤ 3000 then 0 else 1/2

noncomputable def aa (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ 16 then 9/10 else if t ≤ 3000 then 1/10 else 1/2

noncomputable def P1 : General where
  I := 1
  K := 1
  T := 6000
  n := fun _ => 3000
  ℓ := fun _ => 3000
  A := fun _ _ => 1
  C := fun _ => 12
  lamU := 1
  r := fun t x => -(x 0 - aa t) ^ 2
  lamD := fun t _ => lD t

instance : Unique (Fin P1.K) := inferInstanceAs (Unique (Fin 1))
instance : Unique (Fin P1.I) := inferInstanceAs (Unique (Fin 1))
instance : NeZero P1.K := ⟨one_ne_zero⟩

@[simp] lemma P1_T : P1.T = 6000 := rfl
@[simp] lemma P1_n (k : Fin P1.K) : P1.n k = 3000 := rfl
@[simp] lemma P1_l (k : Fin P1.K) : P1.ℓ k = 3000 := rfl
@[simp] lemma P1_A (i : Fin P1.I) (k : Fin P1.K) : P1.A i k = 1 := rfl
@[simp] lemma P1_C (i : Fin P1.I) : P1.C i = 12 := rfl
@[simp] lemma P1_lamU : P1.lamU = 1 := rfl
@[simp] lemma P1_lamD (t : ℕ) (k : Fin P1.K) : P1.lamD t k = lD t := rfl
lemma P1_r (t : ℕ) (x : Fin P1.K → ℝ) : P1.r t x = -(x ⟨0, Nat.one_pos⟩ - aa t) ^ 2 := rfl

def e0 : Fin P1.K := ⟨0, Nat.one_pos⟩
def bt : Fin P1.K → ℕ → ℕ := fun _ t => if t ≤ 4492 then 1 else 2
def nl0 : Fin P1.K → ℕ := fun _ => 3000
def m0 : Fin P1.K → ℕ := fun _ => 1508
noncomputable def ε0 : Fin P1.K → ℝ := fun _ => 193
def B0 : Fin P1.K → ℕ := fun _ => 2

lemma sum_unique_K (f : Fin P1.K → ℝ) : ∑ k, f k = f e0 := by
  rw [Fintype.sum_unique]; exact congrArg _ (Subsingleton.elim _ _)

lemma step_eq (prev : ℕ → Fin P1.K → ℝ) (t : ℕ) (ω : P1.Path) (k : Fin P1.K) :
    P1.stepRate nl0 m0 ε0 bt prev t ω k =
      if t + 3000 ≤ 6000 → ∀ i, (1:ℝ) ≤ P1.Ctil t (t + 3000) ω i then
        max 0 (min 1 (lD t - (ε0 k / (nl0 k : ℝ) + P1.prevErrWith bt prev t ω k / (m0 k : ℝ)) *
          (if 0 < lD t then 1 else 0)))
      else 0 := by
  simp only [General.stepRate, P1_l, P1_A, P1_lamD, P1_T, P1_lamU, Nat.cast_one]
  rfl

lemma bt_ge (k : Fin P1.K) (s : ℕ) : 1 ≤ bt k s := by
  simp only [bt]; split_ifs <;> omega

/-- tail periods of batch 1 have the deterministic rate `1307/3000` -/
lemma rate_tail (t : ℕ) (h1 : 3001 ≤ t) (h2 : t ≤ 4492) (ω : P1.Path) (k : Fin P1.K) :
    P1.rate nl0 m0 ε0 bt t ω k = 1307/3000 := by
  rw [rate_step _ _ _ _ _ _ t (by omega), step_eq]
  have hl : lD t = 1/2 := by unfold lD; rw [if_neg (by omega), if_neg (by omega)]
  have hE : P1.prevErrWith bt (fun s => P1.rate nl0 m0 ε0 bt s ω) t ω k = 0 := by
    unfold General.prevErrWith
    refine Finset.sum_eq_zero (fun s hs => ?_)
    simp only [Finset.mem_filter] at hs
    have := bt_ge k s
    have h3 : bt k t = 1 := by simp [bt]; omega
    omega
  rw [if_pos (fun h => absurd h (by omega)), hl, hE]
  norm_num [ε0, nl0, m0]

lemma rate_zero (t : ℕ) (h1 : 17 ≤ t) (h2 : t ≤ 3000) (ω : P1.Path) (k : Fin P1.K) :
    P1.rate nl0 m0 ε0 bt t ω k = 0 := by
  rw [rate_step _ _ _ _ _ _ t (by omega), step_eq]
  have hl : lD t = 0 := by unfold lD; rw [if_neg (by omega), if_pos h2]
  rw [hl, if_neg (lt_irrefl 0)]
  split_ifs <;> simp

lemma rate_head (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 16) (ω : P1.Path) (k : Fin P1.K) :
    P1.rate nl0 m0 ε0 bt t ω k ≤ 2057/3000 := by
  rw [rate_step _ _ _ _ _ _ t (by omega), step_eq]
  have hl : lD t = 3/4 := by unfold lD; rw [if_pos ⟨h1, h2⟩]
  have hE : P1.prevErrWith bt (fun s => P1.rate nl0 m0 ε0 bt s ω) t ω k = 0 := by
    unfold General.prevErrWith
    refine Finset.sum_eq_zero (fun s hs => ?_)
    simp only [Finset.mem_filter] at hs
    have := bt_ge k s
    have h3 : bt k t = 1 := by simp [bt]; omega
    omega
  rw [hl, hE, if_pos (by norm_num : (0:ℝ) < 3/4)]
  split_ifs
  · norm_num [ε0, nl0, m0]
  · norm_num

lemma rate_nonneg (t : ℕ) (ω : P1.Path) (k : Fin P1.K) : 0 ≤ P1.rate nl0 m0 ε0 bt t ω k := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; simp [General.rate, General.ratesUpTo]
  · rw [rate_step _ _ _ _ _ _ t h, step_eq]
    split_ifs <;> first | exact le_max_left _ _ | norm_num

lemma rate_le_one (t : ℕ) (ω : P1.Path) (k : Fin P1.K) : P1.rate nl0 m0 ε0 bt t ω k ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; simp [General.rate, General.ratesUpTo]
  · rw [rate_step _ _ _ _ _ _ t h, step_eq]
    split_ifs <;> first | exact max_le (by norm_num) (min_le_left _ _) | norm_num


lemma lD_bounds (t : ℕ) : 0 ≤ lD t ∧ lD t ≤ 1 := by
  unfold lD; split_ifs <;> norm_num

lemma aa_bounds (t : ℕ) : 0 < aa t ∧ aa t < 1 := by
  unfold aa; split_ifs <;> norm_num

lemma lD_pos_iff (t : ℕ) : 0 < lD t ↔ ((1 ≤ t ∧ t ≤ 16) ∨ 3001 ≤ t) := by
  unfold lD; split_ifs <;> norm_num <;> omega

lemma sum3000 : ∑ s ∈ Icc 1 3000, lD s = 12 := by
  have h : Icc 1 3000 = Icc 1 16 ∪ Icc 17 3000 := by
    ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [h, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Icc] at ha hb; omega)]
  have h1 : ∑ s ∈ Icc 1 16, lD s = ∑ s ∈ Icc 1 16, (3/4 : ℝ) :=
    Finset.sum_congr rfl (fun s hs => by
      have := Finset.mem_Icc.mp hs
      unfold lD; rw [if_pos this])
  have h2 : ∑ s ∈ Icc 17 3000, lD s = 0 :=
    Finset.sum_eq_zero (fun s hs => by
      have := Finset.mem_Icc.mp hs
      unfold lD; rw [if_neg (by omega), if_pos this.2])
  rw [h1, h2]; simp; norm_num

lemma window_sub (k : Fin P1.K) (t : ℕ) (ht : t ≤ 6000) : P1.window k t ⊆ Icc 1 3000 := by
  intro s hs
  unfold General.window at hs
  rw [Finset.mem_filter] at hs
  simp only [Finset.mem_Icc, P1_T, P1_l, P1_n] at hs ⊢
  omega

lemma window6000 (k : Fin P1.K) : P1.window k 6000 = Icc 1 3000 := by
  ext s
  unfold General.window
  rw [Finset.mem_filter]
  simp only [Finset.mem_Icc, P1_T, P1_l, P1_n]
  omega

lemma omega_iff (x : Fin P1.K → ℝ) : x ∈ P1.Omega ↔ 0 ≤ x e0 ∧ x e0 ≤ 1 := by
  simp only [General.Omega, Set.mem_ofPred_eq, P1_lamU]
  constructor
  · intro h; exact h _
  · intro h k; obtain rfl : k = e0 := Subsingleton.elim _ _; exact h

lemma facts : P1.ModelFacts where
  one_le_I := le_rfl
  one_le_K := le_rfl
  one_le_T := by norm_num
  one_le_n := fun k => by simp
  n_dvd_T := fun k => by simp
  order_i := fun k k' _ => by simp
  order_ii := fun k k' _ _ => by simp
  A_le_one := fun i k => by simp
  A_col := fun k => ⟨⟨0, Nat.one_pos⟩, rfl⟩
  one_le_C := fun i => by simp
  lamU_pos := by simp
  lamU_le_one := by simp
  K_mul_lamU_le_one := by norm_num [P1]

lemma feas : P1.DETHFeasible P1.lamD := by
  refine ⟨fun t _ => ?_, fun t ht i => ?_⟩
  · rw [omega_iff]; exact lD_bounds t
  · rw [P1_T, Finset.mem_Icc] at ht
    rw [sum_unique_K]
    simp only [P1_A, P1_C, P1_lamD, Nat.cast_one, one_mul]
    calc ∑ s ∈ P1.window e0 t, lD s ≤ ∑ s ∈ Icc 1 3000, lD s :=
          Finset.sum_le_sum_of_subset_of_nonneg (window_sub _ t ht.2)
            (fun s _ _ => (lD_bounds s).1)
      _ = 12 := sum3000
      _ = ((12:ℕ):ℝ) := by norm_num

lemma term_le (t : ℕ) (ht : 1 ≤ t) (y : ℝ) (hy : 0 ≤ y) :
    -(y - aa t) ^ 2 ≤ -(lD t - aa t) ^ 2 + (if t ≤ 3000 then 3/10 * (y - lD t) else 0) := by
  rcases (show (1 ≤ t ∧ t ≤ 16) ∨ (17 ≤ t ∧ t ≤ 3000) ∨ 3001 ≤ t by omega) with h | h | h
  · have h1 : lD t = 3/4 := by unfold lD; rw [if_pos h]
    have h2 : aa t = 9/10 := by unfold aa; rw [if_pos h]
    rw [h1, h2, if_pos (by omega)]; nlinarith [sq_nonneg (y - 3/4)]
  · have h1 : lD t = 0 := by unfold lD; rw [if_neg (by omega), if_pos h.2]
    have h2 : aa t = 1/10 := by unfold aa; rw [if_neg (by omega), if_pos h.2]
    rw [h1, h2, if_pos h.2]; nlinarith [sq_nonneg y]
  · have h1 : lD t = 1/2 := by unfold lD; rw [if_neg (by omega), if_neg (by omega)]
    have h2 : aa t = 1/2 := by unfold aa; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, h2, if_neg (by omega)]; nlinarith [sq_nonneg (y - 1/2)]

lemma opt : P1.IsOptDETH P1.lamD := by
  refine ⟨feas, fun lam' hf => ?_⟩
  set y : ℕ → ℝ := fun t => lam' t e0 with hy
  have hy0 : ∀ t ∈ Icc 1 P1.T, 0 ≤ y t := fun t ht => ((omega_iff _).mp (hf.1 t ht)).1
  have hsum : ∑ s ∈ Icc 1 3000, y s ≤ 12 := by
    have := hf.2 6000 (by simp) e0
    rw [sum_unique_K, window6000] at this
    change ∑ s ∈ Icc 1 3000, ((1:ℕ):ℝ) * lam' s e0 ≤ ((12:ℕ):ℝ) at this
    simpa using this
  unfold General.detValue
  calc ∑ t ∈ Icc 1 P1.T, P1.r t (lam' t)
      ≤ ∑ t ∈ Icc 1 P1.T, (P1.r t (P1.lamD t) + (if t ≤ 3000 then 3/10 * (y t - lD t) else 0)) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        rw [P1_r, P1_r]
        exact term_le t (Finset.mem_Icc.mp ht).1 (y t) (hy0 t ht)
    _ = ∑ t ∈ Icc 1 P1.T, P1.r t (P1.lamD t) + 3/10 * (∑ s ∈ Icc 1 3000, y s - 12) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        congr 1
        have hF : (Icc 1 P1.T).filter (fun t => t ≤ 3000) = Icc 1 3000 := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Icc, P1_T]; omega
        rw [hF, ← Finset.mul_sum, Finset.sum_sub_distrib, sum3000]
    _ ≤ ∑ t ∈ Icc 1 P1.T, P1.r t (P1.lamD t) := by linarith

lemma wlog0 : P1.DetWLOG := by
  intro t _ k
  simp only [P1_lamD, P1_lamU]
  unfold lD; split_ifs <;> norm_num

lemma a4 : P1.A4 1 := by
  intro t _
  have hc := aa_bounds t
  refine ⟨⟨?_, ?_⟩, ?_, ⟨fun _ => aa t, fun _ => hc, ?_⟩⟩
  · intro x hx z hz a b ha hb hab
    rw [omega_iff] at hx hz ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · intro x hx z hz hne a b ha hb hab
    rw [P1_r, P1_r, P1_r]
    have hne' : x ⟨0, Nat.one_pos⟩ ≠ z ⟨0, Nat.one_pos⟩ := by
      intro h; apply hne; funext k
      obtain rfl : k = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _; exact h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne')
    have hab' : 0 < a * (1 - a) := mul_pos ha hb
    nlinarith [mul_pos hab' hp]
  · intro x hx
    rw [omega_iff] at hx
    rw [P1_r, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have : x ⟨0, Nat.one_pos⟩ = x e0 := rfl
    rw [this]
    nlinarith
  · intro x _
    rw [P1_r, P1_r]; simp only [sub_self]; nlinarith [sq_nonneg (x ⟨0, Nat.one_pos⟩ - aa t)]

noncomputable def L0 : (Fin P1.K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e0

lemma r_eq (t : ℕ) : P1.r t = fun y : Fin P1.K → ℝ => -(y e0 - aa t) ^ 2 := by
  funext y; rw [P1_r]; rfl

lemma hasD1 (c : ℝ) (x : Fin P1.K → ℝ) :
    HasFDerivAt (fun y : Fin P1.K → ℝ => -(y e0 - c) ^ 2) ((-(2 * (x e0 - c))) • L0) x := by
  have h1 : HasFDerivAt (fun y : Fin P1.K → ℝ => y e0 - c) L0 x := (L0.hasFDerivAt).sub_const c
  have h2 := (h1.pow 2).neg
  have hf : (fun y : Fin P1.K → ℝ => -(y e0 - c) ^ 2) = -(fun y => (y e0 - c) ^ 2) := by
    funext y; simp
  rw [hf]
  refine h2.congr_fderiv ?_
  ext v; simp

lemma fd1 (c : ℝ) : fderiv ℝ (fun y : Fin P1.K → ℝ => -(y e0 - c) ^ 2) =
    fun x => (-(2 * (x e0 - c))) • L0 := by
  funext x; exact (hasD1 c x).fderiv

lemma hasD2 (c : ℝ) (x : Fin P1.K → ℝ) :
    HasFDerivAt (fun x : Fin P1.K → ℝ => (-(2 * (x e0 - c))) • L0) ((-(2:ℝ) • L0).smulRight L0) x := by
  have hg : HasFDerivAt (fun x : Fin P1.K → ℝ => -(2 * (x e0 - c))) (-(2:ℝ) • L0) x := by
    have h1 : HasFDerivAt (fun y : Fin P1.K → ℝ => y e0 - c) L0 x := (L0.hasFDerivAt).sub_const c
    have h2 := (h1.const_mul 2).neg
    have hf : (fun y : Fin P1.K → ℝ => -(2 * (y e0 - c))) = -(fun y => 2 * (y e0 - c)) := by
      funext y; simp
    rw [hf]
    refine h2.congr_fderiv ?_
    ext v; simp
  exact hg.smul_const L0

lemma box (t : ℕ) (z : ℝ) (hz : lD t - 6/25 ≤ z ∧ z ≤ lD t + 6/25) : |z - aa t| ≤ 1 := by
  rw [abs_le]
  unfold lD aa at *
  split_ifs at * <;> constructor <;> linarith [hz.1, hz.2]

lemma a5 : P1.A5 (6/25) (6/25) 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro t _ k h1 h2
    simp only [P1_lamD, P1_lamU] at *
    unfold lD at *
    split_ifs at * <;> norm_num at *
  · intro t ht x hx
    rw [r_eq, fd1]
    refine ⟨(hasD1 _ x).differentiableAt, (hasD2 _ x).differentiableAt, ?_, ?_⟩
    · intro k
      obtain rfl : k = e0 := Subsingleton.elim _ _
      simp only [ContinuousLinearMap.smul_apply, L0, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, abs_neg, abs_mul]
      have := box t (x e0) (by simpa using hx e0)
      rw [abs_two]; linarith
    · intro v
      rw [(hasD2 _ x).fderiv, sum_unique_K]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, L0,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [show -2 * v e0 * v e0 = -(2 * v e0 ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]

lemma nbar : P1.IsNbarK nl0 := by
  intro k
  have hS : P1.cycleStarts k = {1} := by
    simp [General.cycleStarts]
  have hcnt : P1.cycleCount k 1 = 3000 := by
    unfold General.cycleCount
    rw [Finset.filter_true_of_mem (fun s hs => by
      simp only [Finset.mem_Icc, P1_l, P1_n] at hs
      rw [P1_lamD]; exact (lD_pos_iff s).mpr (by omega))]
    simp
  have hsum : 0 < P1.cycleSum k 1 := by
    unfold General.cycleSum
    simp only [P1_l, P1_n, P1_lamD]
    exact Finset.sum_pos (fun s hs => (lD_pos_iff s).mpr (by
      have := Finset.mem_Icc.mp hs; omega)) ⟨3001, by simp⟩
  rw [hS]
  refine ⟨fun t ht _ => ?_, ⟨1, by simp, hsum, hcnt⟩⟩
  rw [Finset.mem_singleton] at ht; subst ht; rw [hcnt]; rfl

lemma hst : P1.Standing 1 2 (6/25) (6/25) nl0 := ⟨facts, opt, wlog0, a4, a5, nbar⟩

lemma hbat : P1.BatchesValid m0 bt B0 := by
  intro k
  refine ⟨rfl, fun t _ _ => ?_, rfl, fun b hb => ?_⟩
  · simp only [bt]; split_ifs <;> omega
  · have hb' : b = 1 ∨ b = 2 := by simp [B0] at hb; omega
    rw [Finset.filter_congr (q := fun t => bt k t = b ∧ ((1 ≤ t ∧ t ≤ 16) ∨ 3001 ≤ t))
      (fun t _ => by rw [P1_lamD, lD_pos_iff])]
    rcases hb' with rfl | rfl
    · have : (Icc 1 P1.T).filter (fun t => bt k t = 1 ∧ ((1 ≤ t ∧ t ≤ 16) ∨ 3001 ≤ t)) =
          Icc 1 16 ∪ Icc 3001 4492 := by
        ext t; rw [Finset.mem_filter]; simp only [Finset.mem_union, Finset.mem_Icc, P1_T, bt]
        split_ifs <;> omega
      rw [this, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro a ha hb
        simp only [Finset.mem_Icc] at ha hb; omega)]
      simp [m0]
    · have : (Icc 1 P1.T).filter (fun t => bt k t = 2 ∧ ((1 ≤ t ∧ t ≤ 16) ∨ 3001 ≤ t)) =
          Icc 4493 6000 := by
        ext t; rw [Finset.mem_filter]; simp only [Finset.mem_Icc, P1_T, bt]
        split_ifs <;> omega
      rw [this]; simp [m0]

lemma hm : ∀ k, 1 ≤ m0 k ∧ m0 k ≤ nl0 k := fun k => ⟨by simp [m0], by simp [m0, nl0]⟩

lemma maxC1 : P1.maxC = 12 := by
  unfold General.maxC
  have : (Finset.univ.sup P1.C : ℕ) = 12 := by
    apply le_antisymm
    · exact Finset.sup_le (fun i _ => le_of_eq (P1_C i))
    · exact le_trans (le_of_eq (P1_C e0').symm) (Finset.le_sup (Finset.mem_univ _))
  rw [this]; norm_num
where e0' : Fin P1.I := ⟨0, Nat.one_pos⟩

lemma hε : ∀ k, 1 < ε0 k ∧
    ε0 k ≤ min ((nl0 k : ℝ) * min 1 ((1 + 4 * (m0 k : ℝ) * min (6/25 : ℝ) (6/25)) /
      (4 * (m0 k : ℝ) + (nl0 k : ℝ)))) (1 + 16 * min P1.maxC (m0 k : ℝ)) := by
  intro k; rw [maxC1]; norm_num [ε0, nl0, m0]


lemma pathProb_nonneg (ω : P1.Path) : 0 ≤ P1.pathProb nl0 m0 ε0 bt ω := by
  unfold General.pathProb
  refine Finset.prod_nonneg (fun t _ => ?_)
  cases h : P1.outcome t ω with
  | none =>
    simp only [General.outcomeProb]
    rw [sum_unique_K]; linarith [rate_le_one t ω e0]
  | some k => exact rate_nonneg t ω k

lemma sum_fin_shift {M : Type} [AddCommMonoid M] (h : ℕ → M) :
    ∑ j : Fin P1.T, h (j.val + 1) = ∑ s ∈ Icc 1 P1.T, h s := by
  rw [Fin.sum_univ_eq_sum_range (fun j => h (j + 1)), Finset.range_eq_Ico,
    Finset.sum_Ico_add' h 0 P1.T 1]
  rfl

lemma delta_val (k : Fin P1.K) (b : ℕ) : P1.delta nl0 ε0 bt k b = 2999/3000 * 48 := by
  have hn : P1.nlMin nl0 = 3000 := by
    unfold General.nlMin; simp [nl0]
  have he : P1.epsMin ε0 = 193 := by
    unfold General.epsMin; simp [ε0]
  have hK : (P1.K : ℝ) = 1 := by norm_num [P1]
  unfold General.delta
  rw [hn, he, hK]
  split_ifs <;> norm_num [ε0]

lemma batch1 (k : Fin P1.K) : P1.batch bt k 1 = Icc 1 4492 := by
  ext t; unfold General.batch; rw [Finset.mem_filter]
  simp only [Finset.mem_Icc, P1_T, bt]; split_ifs <;> omega

/-- the tail count, as a real sum -/
noncomputable def JJ (j : Fin P1.T) : Bool := decide (3001 ≤ j.val + 1 ∧ j.val + 1 ≤ 4492)
noncomputable def AA (a : Option (Fin P1.K)) : Bool := decide (a = some e0)

noncomputable def cnt (ω : P1.Path) : ℕ := ∑ j, if JJ j && AA (ω j) then 1 else 0

lemma cnt_eq (ω : P1.Path) : ((cnt ω : ℕ) : ℝ) = ∑ s ∈ Icc 3001 4492, P1.D s ω e0 := by
  unfold cnt
  push_cast
  have hj : ∀ j : Fin P1.T, ((if JJ j && AA (ω j) then (1:ℝ) else 0)) =
      (fun s => if 3001 ≤ s ∧ s ≤ 4492 then P1.D s ω e0 else 0) (j.val + 1) := by
    intro j
    simp only [General.D, outcome_fin, JJ, AA, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> tauto
  rw [Finset.sum_congr rfl (fun j _ => hj j),
    sum_fin_shift (M := ℝ) (fun s => if 3001 ≤ s ∧ s ≤ 4492 then P1.D s ω e0 else 0),
    ← Finset.sum_filter]
  have : (Icc 1 P1.T).filter (fun s => 3001 ≤ s ∧ s ≤ 4492) = Icc 3001 4492 := by
    ext s; rw [Finset.mem_filter]; simp only [Finset.mem_Icc, P1_T]; omega
  rw [this]

lemma cardJ : (∑ j : Fin P1.T, if JJ j then 1 else 0) = 1492 := by
  have hj : ∀ j : Fin P1.T, (if JJ j then 1 else 0) =
      (fun s => if 3001 ≤ s ∧ s ≤ 4492 then 1 else 0) (j.val + 1) := by
    intro j; simp only [JJ, decide_eq_true_eq]
  rw [Finset.sum_congr rfl (fun j _ => hj j),
    sum_fin_shift (M := ℕ) (fun s => if 3001 ≤ s ∧ s ≤ 4492 then 1 else 0), Finset.sum_boole]
  have : (Icc 1 P1.T).filter (fun s => 3001 ≤ s ∧ s ≤ 4492) = Icc 3001 4492 := by
    ext s; rw [Finset.mem_filter]; simp only [Finset.mem_Icc, P1_T]; omega
  rw [this]; simp

lemma notG (ω : P1.Path) (hc : 709 ≤ cnt ω) :
    ¬ P1.inG nl0 m0 ε0 bt B0 (P1.delta nl0 ε0 bt) ω := by
  intro hG
  have hA := hG e0 1 (by simp [B0]) 4492 (by rw [batch1]; simp)
  rw [batch1, delta_val] at hA
  have hF : (Icc 1 4492).filter (fun s => s ≤ 4492) = Icc 1 16 ∪ (Icc 17 3000 ∪ Icc 3001 4492) := by
    ext s; rw [Finset.mem_filter]; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hF, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_union, Finset.mem_Icc] at ha hb; omega),
    Finset.sum_union (by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_Icc] at ha hb; omega)] at hA
  have hD : ∀ s, 0 ≤ P1.D s ω e0 := fun s => by unfold General.D; split_ifs <;> norm_num
  have h1 : ∑ s ∈ Icc 1 16, P1.err nl0 m0 ε0 bt s ω e0 ≥ ∑ s ∈ Icc 1 16, (-(2057/3000 : ℝ)) :=
    Finset.sum_le_sum (fun s hs => by
      have := Finset.mem_Icc.mp hs
      unfold General.err; linarith [hD s, rate_head s this.1 this.2 ω e0])
  have h2 : ∑ s ∈ Icc 17 3000, P1.err nl0 m0 ε0 bt s ω e0 ≥ 0 :=
    Finset.sum_nonneg (fun s hs => by
      have := Finset.mem_Icc.mp hs
      unfold General.err; rw [rate_zero s this.1 this.2 ω e0]; linarith [hD s])
  have h3 : ∑ s ∈ Icc 3001 4492, P1.err nl0 m0 ε0 bt s ω e0 =
      ∑ s ∈ Icc 3001 4492, P1.D s ω e0 - ∑ s ∈ Icc 3001 4492, (1307/3000 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have := Finset.mem_Icc.mp hs
    unfold General.err; rw [rate_tail s this.1 this.2 ω e0]
  rw [← cnt_eq] at h3
  have hc' : (709 : ℝ) ≤ (cnt ω : ℝ) := by exact_mod_cast hc
  have c1 : ∑ s ∈ Icc 1 16, (-(2057/3000 : ℝ)) = 16 * (-(2057/3000)) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
  have c3 : ∑ s ∈ Icc 3001 4492, (1307/3000 : ℝ) = 1492 * (1307/3000) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
  have := (abs_lt.mp hA).2
  rw [c1] at h1
  rw [c3] at h3
  linarith

noncomputable def GG (c : ℕ) : ℝ := if 709 ≤ c then 1 else 0

lemma prob_ge : P1.prob nl0 m0 ε0 bt (fun ω => ¬ P1.inG nl0 m0 ε0 bt B0 (P1.delta nl0 ε0 bt) ω) ≥
    ∑ ω : P1.Path, (∏ j, qk P1 nl0 m0 ε0 bt j ω (ω j)) * GG (cnt ω) := by
  unfold General.prob General.expect
  refine Finset.sum_le_sum (fun ω _ => ?_)
  rw [← pathProb_eq]
  have hp := pathProb_nonneg ω
  unfold GG
  beta_reduce
  by_cases h1 : 709 ≤ cnt ω
  · rw [if_pos h1, if_pos (notG ω h1)]
  · rw [if_neg h1, mul_zero]
    split_ifs <;> linarith

lemma binom_app : ∑ ω : P1.Path, (∏ j, qk P1 nl0 m0 ε0 bt j ω (ω j)) * GG (cnt ω) =
    EC4Binom.Eb (1307/3000) 1492 GG := by
  have h := EC4Binom.binom_law P1.T (qk P1 nl0 m0 ε0 bt) (qk_causal P1 nl0 m0 ε0 bt)
    (fun j ω => sum_outcomeProb P1 _) JJ (P1.outcomeProb (fun _ => 1307/3000)) AA
    (sum_outcomeProb P1 _) (fun j hj ω => by
      funext a; unfold qk; congr 1; funext k
      have : 3001 ≤ j.val + 1 ∧ j.val + 1 ≤ 4492 := by simpa [JJ] using hj
      exact rate_tail _ this.1 this.2 ω k) GG
  have hp : (∑ a, if AA a then P1.outcomeProb (fun _ => (1307/3000 : ℝ)) a else 0) = 1307/3000 := by
    rw [Fintype.sum_option, sum_unique_K]
    simp [AA, General.outcomeProb]
  rw [hp, cardJ] at h
  exact h

lemma Eb_ge : EC4Binom.Eb (1307/3000) 1492 GG ≥
    (Nat.choose 1492 709 : ℝ) * (1307/3000) ^ 709 * (1693/3000) ^ 783 := by
  rw [EC4Binom.Eb_eq]
  have hmem : 709 ∈ range (1492 + 1) := by simp
  have := Finset.single_le_sum (f := fun i => ((1492).choose i : ℝ) * (1307/3000 : ℝ) ^ i *
      (1 - 1307/3000) ^ (1492 - i) * GG i)
    (fun i _ => by unfold GG; split_ifs <;> positivity) hmem
  have e1 : GG 709 = 1 := by simp [GG]
  have e2 : (1:ℝ) - 1307/3000 = 1693/3000 := by norm_num
  have e3 : 1492 - 709 = 783 := rfl
  beta_reduce at this
  rw [e1, e2, e3, mul_one] at this
  rw [e2]
  exact this

lemma natN : 24000 * 3000 ^ 1492 * (10 ^ 10) ^ 12 <
    1508 * 27182818283 ^ 12 * Nat.choose 1492 709 * 1307 ^ 709 * 1693 ^ 783 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

lemma abs_ineq (c u v w Y Z E : ℝ) (hw : 0 < w) (hY : 0 < Y) (hZ : 0 < Z) (hE : Y / Z < E)
    (hN : 24000 * w ^ 1492 * Z ^ 12 < 1508 * Y ^ 12 * c * u ^ 709 * v ^ 783) :
    24000 / 1508 * (E ^ 12)⁻¹ < c * (u / w) ^ 709 * (v / w) ^ 783 := by
  have hYZ : 0 < Y / Z := div_pos hY hZ
  have h1 : (E ^ 12)⁻¹ < ((Y / Z) ^ 12)⁻¹ :=
    inv_strictAnti₀ (pow_pos hYZ 12) (pow_lt_pow_left₀ hE hYZ.le (by norm_num))
  have h2 : 24000 / 1508 * ((Y / Z) ^ 12)⁻¹ = (24000 * Z ^ 12) / (1508 * Y ^ 12) := by
    field_simp
  have h3 : c * (u / w) ^ 709 * (v / w) ^ 783 = (c * u ^ 709 * v ^ 783) / w ^ 1492 := by
    rw [div_pow, div_pow, show w ^ 1492 = w ^ 709 * w ^ 783 by rw [← pow_add]]
    field_simp
  have h4 : (24000 * Z ^ 12) / (1508 * Y ^ 12) < (c * u ^ 709 * v ^ 783) / w ^ 1492 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc 24000 / 1508 * (E ^ 12)⁻¹ < 24000 / 1508 * ((Y / Z) ^ 12)⁻¹ := by
        exact mul_lt_mul_of_pos_left h1 (by norm_num)
    _ = _ := h2
    _ < _ := h4
    _ = _ := h3.symm

lemma num_bound : (24000 / 1508 : ℝ) * Real.exp (-12) <
    (Nat.choose 1492 709 : ℝ) * (1307 / 3000) ^ 709 * (1693 / 3000) ^ 783 := by
  have hE : (27182818283 : ℝ) / (10 ^ 10) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have he : Real.exp (-12) = (Real.exp 1 ^ 12)⁻¹ := by
    rw [Real.exp_one_pow, Real.exp_neg]; norm_num
  rw [he]
  refine abs_ineq _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hE ?_
  exact_mod_cast natN

lemma rhs_val : ∑ k, 4 * (P1.T : ℝ) / (m0 k : ℝ) *
    Real.exp (min P1.maxC (m0 k : ℝ) * (fun _ => (1:ℝ)) k ^ 2 -
      (P1.epsMin ε0 - 1) / (8 * (P1.K : ℝ)) * (fun _ => (1:ℝ)) k) = 24000 / 1508 * Real.exp (-12) := by
  have he : P1.epsMin ε0 = 193 := by
    unfold General.epsMin; simp [ε0]
  have hK : (P1.K : ℝ) = 1 := by norm_num [P1]
  rw [sum_unique_K, maxC1, he, hK, P1_T]
  simp only [m0]
  norm_num

end EC4Counter
end ReusablePricing.DPCB

open Finset ReusablePricing.DPCB ReusablePricing.DPCB.General ReusablePricing.DPCB.EC4Counter in
theorem solution : ¬ (∀ (P : General) (R Ψ φL φU : ℝ) (nl m : Fin P.K → ℕ) (ε : Fin P.K → ℝ)
    (β : Fin P.K → ℕ → ℕ) (B : Fin P.K → ℕ),
    P.Standing R Ψ φL φU nl → P.BatchesValid m β B →
    (∀ k, 1 ≤ m k ∧ m k ≤ nl k) →
    (∀ k, 1 < ε k ∧
      ε k ≤ min ((nl k : ℝ) * min 1 ((1 + 4 * (m k : ℝ) * min φL φU) / (4 * (m k : ℝ) + (nl k : ℝ))))
                (1 + 16 * min P.maxC (m k : ℝ))) →
    ∀ γ : Fin P.K → ℝ, (∀ k, 0 < γ k ∧ γ k ≤ 1) →
      P.prob nl m ε β (fun ω => ¬ P.inG nl m ε β B (P.delta nl ε β) ω) ≤
        ∑ k, 4 * (P.T : ℝ) / (m k : ℝ) *
          Real.exp (min P.maxC (m k : ℝ) * γ k ^ 2 - (P.epsMin ε - 1) / (8 * (P.K : ℝ)) * γ k)) := by
  intro H
  have h := H P1 1 2 (6/25) (6/25) nl0 m0 ε0 bt B0 hst hbat hm hε (fun _ => 1)
    (fun _ => ⟨one_pos, le_rfl⟩)
  rw [rhs_val] at h
  have h1 := prob_ge
  rw [binom_app] at h1
  have h2 := Eb_ge
  have h3 := num_bound
  exact lt_irrefl _ (lt_of_le_of_lt h (lt_of_lt_of_le h3 (le_trans h2 h1)))

