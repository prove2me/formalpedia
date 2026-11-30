-- Prove2me | solution 1 for FoundationsML.MultiClass.lp_norm_worst_case_rademacher_complexity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:15.054138+00:00
-- url     : https://prove2.me/submissions/0c2757ed-5216-4cc7-8a5b-317db56a106c

import Mathlib
import Theorems.hex_96.hex_c2.Thm_FoundationsML_MultiClass_rademacher_equal_coefficient_khintchine_lower_bound

open Finset

namespace P7Aux

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma rad_cov {I : Type} [Fintype I] [DecidableEq I] (a b : I) :
    ∑ ε : I → Bool, sgn (ε a) * sgn (ε b) = if a = b then (2 : ℝ) ^ Fintype.card I else 0 := by
  split_ifs with hab
  · subst hab
    simp [sgn_sq, Fintype.card_fun, Fintype.card_bool]
  · let fl : (I → Bool) ≃ (I → Bool) :=
      { toFun := fun ε => Function.update ε a (!(ε a))
        invFun := fun ε => Function.update ε a (!(ε a))
        left_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk]
        right_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk] }
    have h := fl.sum_comp (fun ε => sgn (ε a) * sgn (ε b))
    have hneg : ∀ ε : I → Bool, sgn ((fl ε) a) * sgn ((fl ε) b) = -(sgn (ε a) * sgn (ε b)) := by
      intro ε
      have hb : (fl ε) b = ε b := by simp [fl, Function.update, Ne.symm hab]
      have ha : (fl ε) a = !(ε a) := by simp [fl]
      rw [ha, hb]; cases ε a <;> cases ε b <;> simp [sgn]
    simp only [hneg, sum_neg_distrib] at h
    linarith

lemma rad_iso {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (A : Finset I)
    (y : I → EuclideanSpace ℝ (Fin d)) :
    ∑ ε : I → Bool, ‖∑ a ∈ A, sgn (ε a) • y a‖ ^ 2 =
      (2 : ℝ) ^ Fintype.card I * ∑ a ∈ A, ‖y a‖ ^ 2 := by
  have e : ∀ ε : I → Bool, ‖∑ a ∈ A, sgn (ε a) • y a‖ ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, (sgn (ε a) * sgn (ε b)) * inner ℝ (y a) (y b) := by
    intro ε
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (I → Bool))) (t := A)]
  simp_rw [← sum_mul, rad_cov, ite_mul, zero_mul]
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_ite_eq A a, if_pos ha, real_inner_self_eq_norm_sq]

lemma marginal {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (j : ι) (g : β → ℝ) :
    ∑ F : ι → β, g (F j) = (Fintype.card β : ℝ) ^ (Fintype.card ι - 1) * ∑ b, g b := by
  have h := Fintype.prod_sum (fun (k : ι) (b : β) => if k = j then g b else 1)
  have e1 : ∀ F : ι → β, ∏ k, (if k = j then g (F k) else 1) = g (F j) := by
    intro F; rw [prod_ite_eq' univ j]; simp
  simp only [e1] at h
  rw [← h, ← mul_prod_erase univ _ (mem_univ j)]
  simp only [if_true]
  rw [mul_comm]
  congr 1
  rw [prod_congr rfl (g := fun _ => ∑ _b : β, (1 : ℝ))
    fun k hk => by simp only [if_neg (ne_of_mem_erase hk)]]
  simp [card_erase_of_mem (mem_univ j)]

lemma sum_sqrt_le {α : Type} (s : Finset α) (Y : α → ℝ) (hY : ∀ a, 0 ≤ Y a) :
    ∑ a ∈ s, Real.sqrt (Y a) ≤ Real.sqrt (s.card * ∑ a ∈ s, Y a) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun a => Real.sqrt (Y a))
  simpa [Real.sq_sqrt (hY _)] using this

lemma power_mean (c : ℕ) (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ j, a j ^ q) ^ (1 / q) ≤ (c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (∑ j, a j ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hr : 1 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := fun j => a j ^ q) hr
    (fun j _ => Real.rpow_nonneg (ha j) _)
  simp only [card_univ, Fintype.card_fin] at key
  have e2 : ∀ j, (a j ^ q) ^ (2 / q) = a j ^ 2 := by
    intro j
    rw [← Real.rpow_mul (ha j), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  simp_rw [e2] at key
  have hS : 0 ≤ ∑ j, a j ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hS2 : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) key (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hS, Real.mul_rpow (Real.rpow_nonneg hc0 _) hS2, ← Real.rpow_mul hc0,
    ← Real.sqrt_eq_rpow] at this
  convert this using 2 <;> ring


lemma sum_rpow_le {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑ a ∈ s, f a) ^ r ≤ ∑ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (sum_nonneg fun b _ => hf b) hr0.le hr1).trans
      (by linarith)

lemma l2_le_lp {c : ℕ} (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Real.sqrt (∑ j, a j ^ 2) ≤ (∑ j, a j ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h := sum_rpow_le univ (fun j => a j ^ 2) (fun j => sq_nonneg _) (p / 2) (by positivity)
    (by linarith)
  have e : ∀ j, (a j ^ 2) ^ (p / 2) = a j ^ p := by
    intro j
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha j)]; norm_num; ring_nf
  simp only [e] at h
  have hS : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul hS, show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow] at this
  exact this


lemma upper {n c d : ℕ} (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i, ‖x i‖ ≤ B)
    (V : Fin n × Fin c → Fin n × Fin c)
    [Nonempty {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ}] :
    ∑ ε : Fin n × Fin c → Bool,
      (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ a, sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1)) ≤
      Λ * (c : ℝ) ^ (1 / 2 - 1 / max 2 p) * ((2 : ℝ) ^ (n * c) * Real.sqrt (n * c) * B) := by
  set κ : ℝ := (c : ℝ) ^ (1 / 2 - 1 / max 2 p) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let u : (Fin n × Fin c → Bool) → Fin c → EuclideanSpace ℝ (Fin d) := fun ε j =>
    ∑ a ∈ univ.filter (fun a => (V a).2 = j), sgn (ε a) • x (V a).1
  let Y : (Fin n × Fin c → Bool) → ℝ := fun ε => ∑ j, ‖u ε j‖ ^ 2
  have hYnn : ∀ ε, 0 ≤ Y ε := fun ε => sum_nonneg fun j _ => sq_nonneg _
  have hreg : ∀ ε (w : Fin c → EuclideanSpace ℝ (Fin d)),
      ∑ a, sgn (ε a) * inner ℝ (w (V a).2) (x (V a).1) = ∑ j, inner ℝ (w j) (u ε j) := by
    intro ε w
    rw [← sum_fiberwise univ (fun a => (V a).2)]
    refine sum_congr rfl fun j _ => ?_
    simp only [u, inner_sum, inner_smul_right]
    refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.1 ha).2]
  have hbd : ∀ ε (w : Fin c → EuclideanSpace ℝ (Fin d)), (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ →
      ∑ j, inner ℝ (w j) (u ε j) ≤ Λ * κ * Real.sqrt (Y ε) := by
    intro ε w hw
    have h1 : ∑ j, inner ℝ (w j) (u ε j) ≤ ∑ j, ‖w j‖ * ‖u ε j‖ :=
      sum_le_sum fun j _ => real_inner_le_norm _ _
    rcases le_or_gt p 2 with hp2 | hp2
    · have hm : max 2 p = 2 := max_eq_left hp2
      have hκ1 : κ = 1 := by rw [hκ, hm]; norm_num
      rw [hκ1, mul_one]
      calc ∑ j, inner ℝ (w j) (u ε j) ≤ ∑ j, ‖w j‖ * ‖u ε j‖ := h1
        _ ≤ Real.sqrt (∑ j, ‖w j‖ ^ 2) * Real.sqrt (Y ε) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ Λ * Real.sqrt (Y ε) := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact (l2_le_lp _ (fun j => norm_nonneg _) p hp hp2).trans hw
    · have hm : max 2 p = p := max_eq_right hp2.le
      set q : ℝ := p / (p - 1) with hqdef
      have hp1 : 1 < p := by linarith
      have hp0 : 0 < p := by linarith
      have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
      have h1q : 1 / q - 1 / 2 = 1 / 2 - 1 / p := by
        have : p - 1 ≠ 0 := by linarith
        have : p ≠ 0 := hp0.ne'
        simp only [q]; field_simp; ring
      have hq1 : 1 ≤ q := hpq.symm.lt.le
      have hq2 : q ≤ 2 := by
        simp only [q]; rw [div_le_iff₀ (by linarith)]; linarith
      calc ∑ j, inner ℝ (w j) (u ε j) ≤ ∑ j, ‖w j‖ * ‖u ε j‖ := h1
        _ ≤ (∑ j, ‖w j‖ ^ p) ^ (1 / p) * (∑ j, ‖u ε j‖ ^ q) ^ (1 / q) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun j _ => norm_nonneg _)
              (fun j _ => norm_nonneg _)
        _ ≤ Λ * ((c : ℝ) ^ (1 / q - 1 / 2) * Real.sqrt (Y ε)) := by
            apply mul_le_mul hw (power_mean c _ (fun j => norm_nonneg _) q hq1 hq2)
              (Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) _) hΛ
        _ = Λ * κ * Real.sqrt (Y ε) := by rw [h1q, hκ, hm]; ring
  have hsup : ∀ ε, (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ a, sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1)) ≤ Λ * κ * Real.sqrt (Y ε) :=
    fun ε => ciSup_le fun w => (hreg ε w.1).trans_le (hbd ε w.1 w.2)
  have hcard : Fintype.card (Fin n × Fin c) = n * c := by simp
  have hYsum : ∑ ε, Y ε = (2 : ℝ) ^ (n * c) * ∑ a, ‖x (V a).1‖ ^ 2 := by
    simp only [Y, u]
    rw [sum_comm]
    simp_rw [rad_iso, hcard]
    rw [← mul_sum, sum_fiberwise univ (fun a => (V a).2) (fun a => ‖x (V a).1‖ ^ 2)]
  have hYle : ∑ a, ‖x (V a).1‖ ^ 2 ≤ n * c * B ^ 2 := by
    calc ∑ a, ‖x (V a).1‖ ^ 2 ≤ ∑ _a : Fin n × Fin c, B ^ 2 :=
          sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
      _ = n * c * B ^ 2 := by rw [sum_const, card_univ, hcard]; push_cast; ring
  have h2 : (0 : ℝ) ≤ 2 ^ (n * c) := by positivity
  calc ∑ ε : Fin n × Fin c → Bool,
      (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
        ∑ a, sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1))
      ≤ ∑ ε, Λ * κ * Real.sqrt (Y ε) := sum_le_sum fun ε _ => hsup ε
    _ = Λ * κ * ∑ ε, Real.sqrt (Y ε) := by rw [mul_sum]
    _ ≤ Λ * κ * Real.sqrt ((univ : Finset (Fin n × Fin c → Bool)).card * ∑ ε, Y ε) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_le _ _ hYnn) (mul_nonneg hΛ hκ0)
    _ ≤ Λ * κ * Real.sqrt ((2 : ℝ) ^ (n * c) * ((2 : ℝ) ^ (n * c) * (n * c * B ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΛ hκ0)
        apply Real.sqrt_le_sqrt
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, hcard, hYsum]
        push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYle h2) h2
    _ = Λ * κ * ((2 : ℝ) ^ (n * c) * Real.sqrt (n * c) * B) := by
        congr 1
        rw [show (2 : ℝ) ^ (n * c) * ((2 : ℝ) ^ (n * c) * (n * c * B ^ 2)) =
          ((2 : ℝ) ^ (n * c)) ^ 2 * (n * c) * B ^ 2 by ring]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq h2,
          Real.sqrt_sq hB0]


lemma norm_le_lp {c d : ℕ} (w : Fin c → EuclideanSpace ℝ (Fin d)) (p : ℝ) (hp : 0 < p) (j : Fin c) :
    ‖w j‖ ≤ (∑ j, ‖w j‖ ^ p) ^ (1 / p) := by
  have h1 : ‖w j‖ ^ p ≤ ∑ j, ‖w j‖ ^ p :=
    single_le_sum (f := fun j => ‖w j‖ ^ p) (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (mem_univ j)
  have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at this

lemma bdd {n c d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (p Λ : ℝ) (hp : 0 < p)
    (V : Fin n × Fin c → Fin n × Fin c) (ε : Fin n × Fin c → Bool) :
    BddAbove (Set.range fun w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ} =>
      ∑ a, sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1)) := by
  refine ⟨∑ a, Λ * ‖x (V a).1‖, Set.forall_mem_range.2 fun w => sum_le_sum fun a _ => ?_⟩
  have h1 : sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1) ≤ ‖w.1 (V a).2‖ * ‖x (V a).1‖ := by
    have := abs_real_inner_le_norm (w.1 (V a).2) (x (V a).1)
    cases ε a <;> simp [sgn] <;> [linarith [neg_abs_le (inner ℝ (w.1 (V a).2) (x (V a).1))];
      linarith [le_abs_self (inner ℝ (w.1 (V a).2) (x (V a).1))]]
  exact h1.trans (mul_le_mul_of_nonneg_right ((norm_le_lp w.1 p hp _).trans w.2) (norm_nonneg _))


lemma transport1 (n c : ℕ) :
    ∑ ε : Fin n × Fin c → Bool, |∑ a, sgn (ε a)| = ∑ ε : Fin (n * c) → Bool, |∑ k, sgn (ε k)| := by
  let e := (finProdFinEquiv : Fin n × Fin c ≃ Fin (n * c))
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine sum_congr rfl fun ε _ => ?_
  congr 1
  rw [← e.sum_comp]
  simp [Equiv.arrowCongr_apply]

lemma transport2 (n c : ℕ) (j : Fin c) :
    ∑ ε : Fin n × Fin c → Bool, |∑ i, sgn (ε (i, j))| =
      ((2 : ℝ) ^ n) ^ (c - 1) * ∑ δ : Fin n → Bool, |∑ i, sgn (δ i)| := by
  let E : (Fin c → Fin n → Bool) ≃ (Fin n × Fin c → Bool) :=
    { toFun := fun F a => F a.2 a.1
      invFun := fun ε j i => ε (i, j)
      left_inv := fun F => rfl
      right_inv := fun ε => rfl }
  rw [← E.sum_comp]
  have := marginal j (fun δ : Fin n → Bool => |∑ i, sgn (δ i)|)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  push_cast at this
  exact this

lemma lower {n c d : ℕ} (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ) (i0 : Fin n)
    (hK : ∀ m : ℕ, Real.sqrt (m / 2) ≤ (∑ ε : Fin m → Bool, |∑ k, sgn (ε k)|) / 2 ^ m) :
    ∃ V : Fin n × Fin c → Fin n × Fin c,
      Λ * ‖x i0‖ * (c : ℝ) ^ (1 - 1 / max 2 p) * ((2 : ℝ) ^ (n * c) * Real.sqrt (n / 2)) ≤
      ∑ ε : Fin n × Fin c → Bool,
        (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
          ∑ a, sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1)) := by
  have hp0 : 0 < p := by linarith
  set u := x i0 with hu
  set B := ‖u‖ with hBdef
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h0mem : (∑ j, ‖(0 : Fin c → EuclideanSpace ℝ (Fin d)) j‖ ^ p) ^ (1 / p) ≤ Λ := by
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.2 hp0).ne', hΛ]
  -- generic witness lemma
  have hwit : ∀ (V : Fin n × Fin c → Fin n × Fin c) (ε : Fin n × Fin c → Bool)
      (w : Fin c → EuclideanSpace ℝ (Fin d))
      (hw : (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ),
      ∑ a, sgn (ε a) * inner ℝ (w (V a).2) (x (V a).1) ≤
      (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
          ∑ a, sgn (ε a) * inner ℝ (w.1 (V a).2) (x (V a).1)) :=
    fun V ε w hw => le_ciSup_of_le (bdd x p Λ hp0 V ε) ⟨w, hw⟩ le_rfl
  rcases (norm_nonneg u).eq_or_lt with hB0 | hBpos
  · refine ⟨id, ?_⟩
    rw [show B = 0 from hB0.symm, mul_zero, zero_mul, zero_mul]
    exact sum_nonneg fun ε _ => (by simp : (0 : ℝ) ≤ ∑ a, sgn (ε a) * inner ℝ ((0 : Fin c → EuclideanSpace ℝ (Fin d)) (id a).2) (x (id a).1)).trans (hwit id ε 0 h0mem)
  have hBne : B ≠ 0 := hBpos.ne'
  have hBpos' : 0 < B := hBpos
  have hsig : ∀ t : ℝ, |(if 0 ≤ t then (1 : ℝ) else -1)| = 1 := by
    intro t; split_ifs <;> simp
  have hsigt : ∀ t : ℝ, t * (if 0 ≤ t then (1 : ℝ) else -1) = |t| := by
    intro t; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  have hnorm : ∀ (r : ℝ), ‖r • u‖ = |r| * B := fun r => by rw [norm_smul, Real.norm_eq_abs]
  have hinner : ∀ (r : ℝ), inner ℝ (r • u) u = r * B ^ 2 := fun r => by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases le_or_gt p 2 with hp2 | hp2
  · -- one column
    have hm : max 2 p = 2 := max_eq_left hp2
    let j0 : Fin c := ⟨0, hc⟩
    refine ⟨fun _ => (i0, j0), ?_⟩
    have hval : ∀ ε : Fin n × Fin c → Bool, Λ * B * |∑ a, sgn (ε a)| ≤
        (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
          ∑ a, sgn (ε a) * inner ℝ (w.1 ((fun _ => (i0, j0)) a).2) (x ((fun _ => (i0, j0)) a).1)) := by
      intro ε
      set S := ∑ a, sgn (ε a)
      set σ : ℝ := if 0 ≤ S then 1 else -1
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j => if j = j0 then (σ * Λ / B) • u else 0
      have hw : (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ := by
        have : ∑ j, ‖w j‖ ^ p = Λ ^ p := by
          rw [sum_eq_single j0 (fun j _ hj => by simp [w, hj, Real.zero_rpow hp0.ne']) (by simp)]
          have hσ : |σ| = 1 := hsig S
          simp only [w, if_pos rfl, hnorm, abs_div, abs_mul, hσ, one_mul, abs_of_nonneg hΛ,
            abs_of_pos hBpos', div_mul_cancel₀ _ hBne]
        rw [this, ← Real.rpow_mul hΛ, mul_one_div_cancel hp0.ne', Real.rpow_one]
      refine le_trans (le_of_eq ?_) (hwit _ ε w hw)
      simp only [w, if_pos rfl, hinner, ← hu]
      rw [← sum_mul, ← hsigt S]
      field_simp
      ring
    calc Λ * B * (c : ℝ) ^ (1 - 1 / max 2 p) * ((2 : ℝ) ^ (n * c) * Real.sqrt (n / 2))
        = Λ * B * ((2 : ℝ) ^ (n * c) * Real.sqrt ((n * c : ℕ) / 2)) := by
          rw [hm]
          push_cast
          rw [show ((n : ℝ) * c / 2) = c * (n / 2) by ring, Real.sqrt_mul hc0.le,
            Real.sqrt_eq_rpow (c : ℝ)]
          norm_num; ring
      _ ≤ Λ * B * ∑ ε : Fin n × Fin c → Bool, |∑ a, sgn (ε a)| := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΛ hBpos.le)
          rw [transport1]
          have := hK (n * c)
          rw [le_div_iff₀ (by positivity)] at this
          linarith
      _ = ∑ ε : Fin n × Fin c → Bool, Λ * B * |∑ a, sgn (ε a)| := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun ε _ => hval ε
  · -- spread over all columns
    have hm : max 2 p = p := max_eq_right hp2.le
    refine ⟨fun a => (i0, a.2), ?_⟩
    set θ : ℝ := Λ * (c : ℝ) ^ (-1 / p) with hθ
    have hθ0 : 0 ≤ θ := mul_nonneg hΛ (Real.rpow_nonneg hc0.le _)
    have hval : ∀ ε : Fin n × Fin c → Bool, θ * B * ∑ j, |∑ i, sgn (ε (i, j))| ≤
        (⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
          ∑ a, sgn (ε a) * inner ℝ (w.1 ((fun a : Fin n × Fin c => (i0, a.2)) a).2)
            (x ((fun a : Fin n × Fin c => (i0, a.2)) a).1)) := by
      intro ε
      let S : Fin c → ℝ := fun j => ∑ i, sgn (ε (i, j))
      let σ : Fin c → ℝ := fun j => if 0 ≤ S j then 1 else -1
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j => (σ j * θ / B) • u
      have hw : (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ := by
        have hwj : ∀ j, ‖w j‖ = θ := by
          intro j
          simp only [w, hnorm, abs_div, abs_mul, σ, hsig, one_mul, abs_of_nonneg hθ0,
            abs_of_pos hBpos', div_mul_cancel₀ _ hBne]
        have : ∑ j, ‖w j‖ ^ p = Λ ^ p := by
          simp only [hwj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hθ]
          rw [Real.mul_rpow hΛ (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
            show -1 / p * p = -1 by field_simp, Real.rpow_neg_one]
          field_simp
        rw [this, ← Real.rpow_mul hΛ, mul_one_div_cancel hp0.ne', Real.rpow_one]
      refine le_trans (le_of_eq ?_) (hwit _ ε w hw)
      simp only [w, hinner, ← hu]
      rw [Fintype.sum_prod_type, sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change θ * B * |S j| = ∑ i, sgn (ε (i, j)) * (σ j * θ / B * B ^ 2)
      rw [← sum_mul]
      change θ * B * |S j| = S j * (σ j * θ / B * B ^ 2)
      rw [← hsigt (S j)]
      field_simp
      ring
    calc Λ * B * (c : ℝ) ^ (1 - 1 / max 2 p) * ((2 : ℝ) ^ (n * c) * Real.sqrt (n / 2))
        = θ * B * (c * ((2 : ℝ) ^ (n * c) * Real.sqrt (n / 2))) := by
          rw [hm, hθ, show (1 : ℝ) - 1 / p = 1 + (-1 / p) by ring, Real.rpow_add hc0, Real.rpow_one]
          ring
      _ ≤ θ * B * ∑ j : Fin c, ∑ ε : Fin n × Fin c → Bool, |∑ i, sgn (ε (i, j))| := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hθ0 hBpos.le)
          simp_rw [transport2]
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have := hK n
          rw [le_div_iff₀ (by positivity)] at this
          have e : (2 : ℝ) ^ (n * c) = ((2 : ℝ) ^ n) ^ (c - 1) * 2 ^ n := by
            rw [← pow_mul, ← pow_add]; congr 1
            rcases Nat.exists_eq_add_of_le hc with ⟨c', rfl⟩
            simp [Nat.mul_add, Nat.add_comm]
          rw [e, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ∑ ε : Fin n × Fin c → Bool, θ * B * ∑ j, |∑ i, sgn (ε (i, j))| := by
          rw [sum_comm, mul_sum]
      _ ≤ _ := sum_le_sum fun ε _ => hval ε

end P7Aux

open P7Aux

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ) :
    let B : ℝ := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖x i‖)
    let rad : (Fin n × Fin c → Fin n × Fin c) → ℝ := fun V =>
      (∑ ε : Fin n × Fin c → Bool,
        ⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
          ∑ a, (if ε a then (1 : ℝ) else -1) * inner ℝ (w.1 (V a).2) (x (V a).1)) /
        2 ^ (n * c) / (n * c)
    (∀ V, rad V ≤ Λ * B / Real.sqrt n * (c : ℝ) ^ (-1 / max 2 p)) ∧
    (∃ V, Λ * B / Real.sqrt (2 * n) * (c : ℝ) ^ (-1 / max 2 p) ≤ rad V) := by
  intro B rad
  have hp0 : 0 < p := by linarith
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty)
    (fun i => ‖x i‖)
  have hB : ∀ i, ‖x i‖ ≤ B := fun i => le_sup' (fun i => ‖x i‖) (mem_univ i)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i0)
  haveI : Nonempty {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ} :=
    ⟨⟨0, by simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.2 hp0).ne', hΛ]⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hN : (0 : ℝ) < n * c := mul_pos hn0 hc0
  have h2 : (0 : ℝ) < 2 ^ (n * c) := by positivity
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hsc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hcm : (c : ℝ) ^ (-1 / max 2 p) * Real.sqrt c = (c : ℝ) ^ (1 / 2 - 1 / max 2 p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc0]; ring_nf
  have hcm1 : (c : ℝ) ^ (1 - 1 / max 2 p) = c * (c : ℝ) ^ (-1 / max 2 p) := by
    rw [show (1 : ℝ) - 1 / max 2 p = 1 + (-1 / max 2 p) by ring, Real.rpow_add hc0, Real.rpow_one]
  refine ⟨fun V => ?_, ?_⟩
  · have hU := upper hc x p Λ hp hΛ B hB0 hB V
    calc rad V ≤ Λ * (c : ℝ) ^ (1 / 2 - 1 / max 2 p) * ((2 : ℝ) ^ (n * c) * Real.sqrt (n * c) * B) /
          2 ^ (n * c) / (n * c) := by
          apply div_le_div_of_nonneg_right _ hN.le
          exact div_le_div_of_nonneg_right hU h2.le
      _ = Λ * B / Real.sqrt n * (c : ℝ) ^ (-1 / max 2 p) := by
          rw [← hcm, Real.sqrt_mul hn0.le]
          field_simp
          simp only [Real.sq_sqrt hc0.le, Real.sq_sqrt hn0.le]
          try ring
  · have hK : ∀ m : ℕ, Real.sqrt (m / 2) ≤ (∑ ε : Fin m → Bool, |∑ k, sgn (ε k)|) / 2 ^ m :=
      fun m => FoundationsML.MultiClass.rademacher_equal_coefficient_khintchine_lower_bound m
    obtain ⟨V, hV⟩ := lower hc x p Λ hp hΛ i0 hK
    refine ⟨V, ?_⟩
    rw [← hi0] at hV
    calc Λ * B / Real.sqrt (2 * n) * (c : ℝ) ^ (-1 / max 2 p)
        = Λ * B * (c : ℝ) ^ (1 - 1 / max 2 p) * ((2 : ℝ) ^ (n * c) * Real.sqrt (n / 2)) /
          2 ^ (n * c) / (n * c) := by
          rw [hcm1, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hs2 : 0 < Real.sqrt 2 := by positivity
          field_simp
          simp only [Real.sq_sqrt hc0.le, Real.sq_sqrt hn0.le]
          try ring
      _ ≤ rad V := by
          apply div_le_div_of_nonneg_right _ hN.le
          exact div_le_div_of_nonneg_right hV h2.le
