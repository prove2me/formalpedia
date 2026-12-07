-- Prove2me | solution 1 for CalendarDependentRM.lemma_J_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:34:52.940203+00:00
-- url     : https://prove2.me/submissions/0ced7634-88f4-4a70-98a8-1eb82127dc83

import Mathlib
import Definitions.hex_51.hex_34.Def_CalendarDependentRM_DemandChain_Qker
open scoped Classical

namespace CalendarDependentRM.LemmaJ1Aux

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

lemma marginal_eq {K T : ℕ} (C : DemandChain K T) (k : Fin K) (q : Fin T) :
    C.marginal k q = gm C.D0 (trOf C) ((k : ℕ) + 1) q := by
  have h := sum_pathProb_prev C k (fun _ p => if p = q then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  have h2 : C.marginal k q = ∑ d, if d k = q then C.pathProb d else 0 := by
    unfold DemandChain.marginal DemandChain.prob
    exact Finset.sum_congr rfl fun d _ => by congr 1
  rw [h2, h]
  simp [gm, trOf, k.isLt]

lemma gm_sum {K T : ℕ} (C : DemandChain K T) :
    ∀ j ≤ K, ∑ q, gm C.D0 (trOf C) j q = 1 := by
  intro j
  induction j with
  | zero => intro _; simp [gm]
  | succ j ih =>
    intro hj
    simp only [gm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ p, ∑ q, trOf C j p q = 1 := fun p => by
      simp [trOf, show j < K by omega, C.trans_sum]
    simp [this, ih (by omega)]

lemma ms_sum {K T : ℕ} (C : DemandChain K T) (k : ℕ) (p : Fin T) :
    ∀ n, k + n < K → ∑ q, DemandChain.multiStep C.trans k n p q = 1 := by
  intro n
  induction n with
  | zero => intro _; simp [DemandChain.multiStep]
  | succ n ih =>
    intro hn
    simp only [DemandChain.multiStep, dif_pos (show k + n + 1 < K by omega)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, C.trans_sum, mul_one]
    exact ih (by omega)

lemma main {K T : ℕ} (C : DemandChain K T) {ε : ℝ} (hε1 : ε ≠ 1) (k : ℕ) (p : Fin T) :
    ∀ n, k + n < K → ∀ q,
      DemandChain.multiStep C.trans k n p q - gm C.D0 (trOf C) (k + n + 1) q =
        (1 - ε) ^ n * (DemandChain.multiStep (C.Qker ε) k n p q - gm C.D0 (trOf C) (k + n + 1) q) := by
  have hc : (1 - ε) ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
  intro n
  induction n with
  | zero => intro _ q; simp [DemandChain.multiStep]
  | succ n ih =>
    intro hn q
    have hm : k + n + 1 < K := by omega
    set G := gm C.D0 (trOf C)
    set a := fun s => DemandChain.multiStep C.trans k n p s
    set b := fun s => DemandChain.multiStep (C.Qker ε) k n p s
    set tr := C.trans ⟨k + n + 1, hm⟩
    have hG' : G (k + (n + 1) + 1) q = ∑ s, G (k + n + 1) s * tr s q := by
      show gm _ _ (k + n + 1 + 1) q = _
      simp [gm, trOf, hm, tr, G]
    have hQ : ∀ s, C.Qker ε ⟨k + n + 1, hm⟩ s q =
        (1 / (1 - ε)) * (tr s q - ε * G (k + (n + 1) + 1) q) := fun s => by
      simp only [DemandChain.Qker, marginal_eq]; rfl
    have hsa : ∑ s, a s = 1 := ms_sum C k p n (by omega)
    have hsg : ∑ s, G (k + n + 1) s = 1 := gm_sum C _ (by omega)
    have ih' := fun s => ih (by omega) s
    have hab : ∑ s, (b s - G (k + n + 1) s) = 0 := by
      have : (1 - ε) ^ n * ∑ s, (b s - G (k + n + 1) s) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_congr rfl fun s _ => ih' s, Finset.sum_sub_distrib]
        change ∑ s, a s - _ = 0
        rw [hsa, hsg]; ring
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hc)
    have hD : DemandChain.multiStep C.trans k (n + 1) p q = ∑ s, a s * tr s q := by
      simp [DemandChain.multiStep, hm, a, tr]
    have hY : DemandChain.multiStep (C.Qker ε) k (n + 1) p q =
        ∑ s, b s * C.Qker ε ⟨k + n + 1, hm⟩ s q := by
      simp [DemandChain.multiStep, hm, b]
    rw [hD, hY]
    simp only [hQ]
    set g' := G (k + (n + 1) + 1) q
    have e1 : ∑ s, b s * (1 / (1 - ε) * (tr s q - ε * g')) - g' =
        1 / (1 - ε) * ∑ s, (b s - G (k + n + 1) s) * tr s q := by
      have hb : ∑ s, b s = 1 := by
        have := hab; rw [Finset.sum_sub_distrib, hsg] at this; linarith
      have : ∑ s, b s * (1 / (1 - ε) * (tr s q - ε * g')) =
          1 / (1 - ε) * (∑ s, b s * tr s q) - 1 / (1 - ε) * ε * g' * ∑ s, b s := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hb]
      have h3 : ∑ s, (b s - G (k + n + 1) s) * tr s q = ∑ s, b s * tr s q - g' := by
        rw [hG', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h3]
      field_simp
      ring
    have e2 : ∑ s, a s * tr s q - g' = (1 - ε) ^ n * ∑ s, (b s - G (k + n + 1) s) * tr s q := by
      rw [hG', ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := ih' s
      change a s - G (k + n + 1) s = (1 - ε) ^ n * (b s - G (k + n + 1) s) at this
      linear_combination tr s q * this
    rw [e1, e2, pow_succ]
    field_simp

end CalendarDependentRM.LemmaJ1Aux

theorem solution {K T : ℕ} (C : CalendarDependentRM.DemandChain K T) {ε : ℝ} (hε : 0 < ε)
    (hmin : C.Minorized ε) (k ℓ : Fin K) (hkℓ : k < ℓ) (p q : Fin T) :
    CalendarDependentRM.DemandChain.multiStep C.trans k ((ℓ : ℕ) - k) p q - C.marginal ℓ q =
      (1 - ε) ^ ((ℓ : ℕ) - k) *
        (CalendarDependentRM.DemandChain.multiStep (C.Qker ε) k ((ℓ : ℕ) - k) p q -
          C.marginal ℓ q) := by
  open CalendarDependentRM CalendarDependentRM.LemmaJ1Aux in
  have hkl : (k : ℕ) < ℓ := hkℓ
  rw [marginal_eq]
  by_cases hε1 : ε = 1
  · subst hε1
    have hl0 : (ℓ : ℕ) ≠ 0 := by omega
    have hT : Fintype.card (Fin T) ≤ 1 := by
      have h1 := C.trans_sum ℓ q
      have h2 : ∑ _r : Fin T, (1 : ℝ) ≤ ∑ r, C.trans ℓ q r :=
        Finset.sum_le_sum fun r _ => hmin ℓ hl0 q r
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h1] at h2
      exact_mod_cast h2
    have hs : ∀ (f : Fin T → ℝ), ∑ r, f r = f q := fun f => by
      rw [Fintype.sum_eq_single q]
      intro r _; exact absurd (Fintype.card_le_one_iff.mp hT r q) ‹_›
    have h1 := ms_sum C k p ((ℓ : ℕ) - k) (by omega)
    have h2 := gm_sum C ((ℓ : ℕ) + 1) (by omega)
    rw [hs] at h1 h2
    rw [h1, h2, sub_self, zero_pow (by omega), zero_mul]
  · have := main C hε1 k p ((ℓ : ℕ) - k) (by omega) q
    rwa [show (k : ℕ) + ((ℓ : ℕ) - k) + 1 = (ℓ : ℕ) + 1 by omega] at this
