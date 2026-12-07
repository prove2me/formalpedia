-- Prove2me | solution 1 for CalendarDependentRM.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:30:45.112597+00:00
-- url     : https://prove2.me/submissions/6b6fccf6-7dc9-4f3f-bbff-d35f3161581f

import Mathlib
import Definitions.hex_e3.hex_9f.Def_CalendarDependentRM_Instance_IsFeasible12

open scoped Classical

namespace CalendarDependentRM.LemmaB2Aux

open CalendarDependentRM

variable {T : ℕ} (D0 : Fin T) (tr : ℕ → Fin T → Fin T → ℝ)

/-- Demand before index `k` on a path of length `n`. -/
def pv {n : ℕ} (d : Fin n → Fin T) (k : ℕ) : Fin T :=
  if k = 0 then D0 else if h : k - 1 < n then d ⟨k - 1, h⟩ else D0

/-- Path probability for a path of length `n`. -/
noncomputable def pp {n : ℕ} (d : Fin n → Fin T) : ℝ :=
  ∏ k : Fin n, tr k (pv D0 d k) (d k)

/-- Law of the demand before index `k`. -/
noncomputable def gm : ℕ → Fin T → ℝ
  | 0, q => if D0 = q then 1 else 0
  | k + 1, q => ∑ p, gm k p * tr k p q

lemma pv_snoc {n : ℕ} (d : Fin n → Fin T) (x : Fin T) (k : ℕ) (hk : k ≤ n) :
    pv D0 (Fin.snoc d x : Fin (n + 1) → Fin T) k = pv D0 d k := by
  unfold pv
  by_cases h0 : k = 0
  · simp [h0]
  · have h1 : k - 1 < n := by omega
    have h2 : k - 1 < n + 1 := by omega
    simp only [h0, if_false, dif_pos h1, dif_pos h2]
    simp [Fin.snoc, h1]

lemma pp_snoc {n : ℕ} (d : Fin n → Fin T) (x : Fin T) :
    pp D0 tr (Fin.snoc d x : Fin (n + 1) → Fin T) = pp D0 tr d * tr n (pv D0 d n) x := by
  unfold pp
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.val_castSucc, pv_snoc D0 d x i (by omega), Fin.snoc_castSucc]
  · rw [Fin.val_last, pv_snoc D0 d x n le_rfl, Fin.snoc_last]

lemma sum_snoc {n : ℕ} (F : (Fin (n + 1) → Fin T) → ℝ) :
    ∑ d, F d = ∑ d : Fin n → Fin T, ∑ x, F (Fin.snoc d x) := by
  rw [← (Fin.snocEquiv (fun _ => Fin T)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma pv_last {n : ℕ} (d : Fin (n + 1) → Fin T) : pv D0 d (n + 1) = d (Fin.last n) := by
  simp [pv, Fin.last]

lemma law_prev (n : ℕ) (g : Fin T → ℝ) :
    ∑ d : Fin n → Fin T, pp D0 tr d * g (pv D0 d n) = ∑ q, gm D0 tr n q * g q := by
  induction n generalizing g with
  | zero => simp [pp, pv, gm]
  | succ n ih =>
    rw [sum_snoc]
    have := ih (fun q => ∑ x, tr n q x * g x)
    simp only [pp_snoc, pv_last, Fin.snoc_last]
    calc ∑ d : Fin n → Fin T, ∑ x, pp D0 tr d * tr n (pv D0 d n) x * g x
        = ∑ d : Fin n → Fin T, pp D0 tr d * ∑ x, tr n (pv D0 d n) x * g x := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ q, gm D0 tr n q * ∑ x, tr n q x * g x := this
      _ = ∑ x, gm D0 tr (n + 1) x * g x := by
          simp only [gm, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma law_joint (N : ℕ) (hsum : ∀ k < N, ∀ q, ∑ p, tr k q p = 1) (n : ℕ) (hn : n ≤ N)
    (k : ℕ) (hk : k < n) (f : Fin T → Fin T → ℝ) :
    ∑ d : Fin n → Fin T, pp D0 tr d * f (pv D0 d k) (d ⟨k, hk⟩) =
      ∑ q, ∑ p, gm D0 tr k q * tr k q p * f q p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_snoc]
    simp only [pp_snoc]
    by_cases hkn : k = n
    · subst hkn
      have := law_prev D0 tr k (fun q => ∑ x, tr k q x * f q x)
      simp only [pv_snoc D0 _ _ k le_rfl]
      calc ∑ d : Fin k → Fin T, ∑ x, pp D0 tr d * tr k (pv D0 d k) x *
              f (pv D0 d k) ((Fin.snoc d x : Fin (k + 1) → Fin T) ⟨k, hk⟩)
          = ∑ d : Fin k → Fin T, pp D0 tr d * ∑ x, tr k (pv D0 d k) x * f (pv D0 d k) x := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [this, Fin.snoc_last]; ring
        _ = _ := this
        _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · have hk' : k < n := by omega
      rw [← ih (by omega) hk']
      refine Finset.sum_congr rfl fun d _ => ?_
      have hc : (⟨k, hk⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, hk'⟩ := rfl
      have hp : ∀ x, pv D0 (Fin.snoc d x : Fin (n + 1) → Fin T) k = pv D0 d k :=
        fun x => pv_snoc D0 d x k (by omega)
      simp only [hp, hc, Fin.snoc_castSucc]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum n (by omega)]
      ring

lemma div_mul_cancel_of_le {a b m : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : b / a * (m * a) = m * b := by
  rcases eq_or_lt_of_le (hb.trans hba) with h | h
  · have : b = 0 := le_antisymm (h ▸ hba) hb
    simp [this, ← h]
  · field_simp

open DemandChain in
/-- Kernels of `C`, extended by `0` past the last stage. -/
noncomputable def trOf {K T : ℕ} (C : DemandChain K T) (k : ℕ) (q p : Fin T) : ℝ :=
  if h : k < K then C.trans ⟨k, h⟩ q p else 0

lemma pathProb_eq {K T : ℕ} (C : DemandChain K T) (d : Fin K → Fin T) :
    C.pathProb d = pp C.D0 (trOf C) d := by
  unfold DemandChain.pathProb pp
  refine Finset.prod_congr rfl fun k _ => ?_
  have hp : C.prev d k = pv C.D0 d k := by
    unfold DemandChain.prev pv
    by_cases h0 : (k : ℕ) = 0
    · simp [h0]
    · simp [h0, show (k : ℕ) - 1 < K by omega]
  simp [trOf, hp]

/-- Shared marginal lemma: the joint law of `(D^{k-1}, D^k)` is `gm k q * trans k q p`. -/
lemma sum_pathProb_prev {K T : ℕ} (C : DemandChain K T) (k : Fin K) (f : Fin T → Fin T → ℝ) :
    ∑ d, C.pathProb d * f (C.prev d k) (d k) =
      ∑ q, ∑ p, gm C.D0 (trOf C) k q * C.trans k q p * f q p := by
  have hsum : ∀ k < K, ∀ q, ∑ p, trOf C k q p = 1 := fun k hk q => by
    simp [trOf, hk, C.trans_sum]
  have h := law_joint C.D0 (trOf C) K hsum K le_rfl k k.isLt f
  have hp : ∀ d : Fin K → Fin T, C.prev d k = pv C.D0 d k := fun d => by
    unfold DemandChain.prev pv
    by_cases h0 : (k : ℕ) = 0
    · simp [h0]
    · simp [h0, show (k : ℕ) - 1 < K by omega]
  simp only [pathProb_eq, hp]
  rw [h]
  simp [trOf, k.isLt]

lemma tail_succ {K T : ℕ} (C : DemandChain K T) (k : Fin K) (q t : Fin T) :
    C.tail k q t = C.trans k q t + C.tail k q (t + 1) := by
  unfold DemandChain.tail
  rw [Finset.sum_filter, Finset.sum_filter,
    show C.trans k q t = ∑ p, if t = p then C.trans k q p else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : t = p
  · subst h; simp
  · have : (t : ℕ) ≠ p := fun e => h (Fin.ext e)
    by_cases h2 : (t : ℕ) ≤ p
    · simp [h, h2, show (t : ℕ) + 1 ≤ p by omega]
    · simp [h, h2, show ¬ ((t : ℕ) + 1 ≤ p) by omega]

lemma tail_nonneg {K T : ℕ} (C : DemandChain K T) (k : Fin K) (q : Fin T) (t : ℕ) :
    0 ≤ C.tail k q t :=
  Finset.sum_nonneg fun p _ => C.trans_nonneg k q p

lemma tail_zero {K T : ℕ} (C : DemandChain K T) (k : Fin K) (q : Fin T) : C.tail k q 0 = 1 := by
  simp [DemandChain.tail, C.trans_sum]

lemma w_key {K T : ℕ} (C : DemandChain K T) {w : Fin K → Fin T → Fin T → ℝ} (hw : C.IsW w) :
    ∀ (k : ℕ) (hk : k < K) (t : ℕ) (ht : t < T) (q : Fin T),
      w ⟨k, hk⟩ ⟨t, ht⟩ q = gm C.D0 (trOf C) k q * C.tail ⟨k, hk⟩ q t := by
    intro k
    induction k with
    | zero =>
      intro hk t
      induction t with
      | zero =>
        intro ht q
        rw [tail_zero, mul_one]
        exact hw.init hk q
      | succ t iht =>
        intro ht q
        rw [hw.period _ q t ht, iht (by omega), DemandChain.theta]
        exact div_mul_cancel_of_le (tail_nonneg C _ q _)
          (by have := tail_succ C ⟨0, hk⟩ q ⟨t, by omega⟩
              have := C.trans_nonneg ⟨0, hk⟩ q ⟨t, by omega⟩
              simp only at *; linarith)
    | succ k ihk =>
      intro hk t
      induction t with
      | zero =>
        intro ht q
        rw [tail_zero, mul_one]
        refine (hw.stage k hk q).trans ?_
        simp only [gm, trOf, show k < K by omega, dif_pos]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ihk (by omega) q q.isLt p, DemandChain.theta]
        have e := tail_succ C ⟨k, by omega⟩ p q
        rw [sub_mul, one_mul, div_mul_cancel_of_le (tail_nonneg C _ p _)
          (by have := C.trans_nonneg ⟨k, by omega⟩ p q; linarith)]
        rw [e]; ring
      | succ t iht =>
        intro ht q
        rw [hw.period _ q t ht, iht (by omega), DemandChain.theta]
        exact div_mul_cancel_of_le (tail_nonneg C _ q _)
          (by have := tail_succ C ⟨k + 1, hk⟩ q ⟨t, by omega⟩
              have := C.trans_nonneg ⟨k + 1, hk⟩ q ⟨t, by omega⟩
              simp only at *; linarith)

lemma w_eq {K T : ℕ} (C : DemandChain K T) {w : Fin K → Fin T → Fin T → ℝ} (hw : C.IsW w)
    (k : Fin K) (t q : Fin T) : w k t q = gm C.D0 (trOf C) k q * C.tail k q t :=
  w_key C hw k k.isLt t t.isLt q

lemma prob_reach {K T : ℕ} (C : DemandChain K T) (k : Fin K) (t q : Fin T) :
    gm C.D0 (trOf C) k q * C.tail k q t = C.prob (C.reach k t q) := by
  have h := sum_pathProb_prev C k (fun q' p => if (t ≤ p ∧ q' = q) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  have h2 : C.prob (C.reach k t q) = ∑ x, ∑ p,
      if t ≤ p ∧ x = q then gm C.D0 (trOf C) k x * C.trans k x p else 0 := by
    rw [← h]
    unfold DemandChain.prob DemandChain.reach
    exact Finset.sum_congr rfl fun d _ => by congr 1
  rw [h2, Finset.sum_comm]
  simp only [ite_and, DemandChain.tail, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero,
    Fin.le_def]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

end CalendarDependentRM.LemmaB2Aux

theorem solution {K T : ℕ} (C : CalendarDependentRM.DemandChain K T)
    {w : Fin K → Fin T → Fin T → ℝ} (hw : C.IsW w)
    (k : Fin K) (t q : Fin T) :
    w k t q = C.prob (C.reach k t q) := by
  rw [CalendarDependentRM.LemmaB2Aux.w_eq C hw k t q, CalendarDependentRM.LemmaB2Aux.prob_reach]

