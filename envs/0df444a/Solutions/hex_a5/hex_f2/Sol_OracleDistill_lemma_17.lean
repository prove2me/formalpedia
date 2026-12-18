-- Prove2me | solution 1 for OracleDistill.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:28.29891+00:00
-- url     : https://prove2.me/submissions/3da2ae01-59e8-4639-b974-8f53c81652e7

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4
import Theorems.hex_a7.hex_d5.Thm_OracleDistill_lemma_22
import Theorems.hex_1a.hex_01.Thm_OracleDistill_lemma_16

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L17

open Real

noncomputable def dq (q l : ℝ) : ℝ := l * logb 2 (l / q) + (1 - l) * logb 2 ((1 - l) / (1 - q))

lemma klB_eq (l p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : klB l p = ((dq p l : ℝ) : EReal) := by
  unfold klB klTerm dq
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := by linarith
  by_cases h0 : l = 0
  · subst h0; simp [hp1']
  · by_cases h1 : 1 - l = 0
    · rw [if_neg h0, if_neg hp0', if_pos h1, h1]
      simp
    · rw [if_neg h0, if_neg hp0', if_neg h1, if_neg hp1']
      rfl

def supp {n : ℕ} (c : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => c i = true

lemma weight_eq {n : ℕ} (c : Bits n) : weight c = (supp c).card := rfl

lemma supp_bij {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), f (supp c) =
      ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f T := by
  apply Finset.sum_nbij' (fun c => supp c) (fun T i => decide (i ∈ T))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, ← weight_eq, hc]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hf : supp (fun i => decide (i ∈ T)) = T := by ext i; simp [supp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_eq, hf]; exact hT'.2
  · intro c _; funext i; simp [supp]
  · intro T _; ext i; simp [supp]
  · intro c _; rfl

lemma weight_le {n : ℕ} (c : Bits n) : weight c ≤ n := by
  unfold weight
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i = true)
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have := supp_bij (n := n) j (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma sum_weight {n : ℕ} (f : ℕ → ℝ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * f w = ∑ z : Bits n, f (weight z) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const,
    nsmul_eq_mul, card_weight]

lemma hitProb_prod {L : ℕ} (η : ℝ) (h : Fin L → Bool) :
    hitProb η h = ∏ l, (if h l = true then η else 1 - η) := by
  unfold hitProb weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  rw [Finset.filter_not, Finset.card_univ_sdiff, Fintype.card_fin]

lemma hitProb_nonneg {L : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : Fin L → Bool) :
    0 ≤ hitProb η h := by
  unfold hitProb
  apply mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma mgf {L : ℕ} (η t : ℝ) (P : Fin L → Prop) [DecidablePred P] :
    ∑ h : Fin L → Bool, hitProb η h *
      Real.exp (t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) =
      (1 - η + η * Real.exp t) ^ (Finset.univ.filter fun l => P l).card := by
  have e1 : ∀ h : Fin L → Bool, hitProb η h *
      Real.exp (t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) =
      ∏ l, ((if h l = true then η else 1 - η) * (if h l = true ∧ P l then Real.exp t else 1)) := by
    intro h
    rw [hitProb_prod, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
    ring_nf
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun l (b : Bool) => (if b = true then η else 1 - η) *
      (if b = true ∧ P l then Real.exp t else 1))]
  have e2 : ∀ l, ∑ b : Bool, ((if b = true then η else 1 - η) *
      (if b = true ∧ P l then Real.exp t else 1)) = if P l then 1 - η + η * Real.exp t else 1 := by
    intro l
    rw [Fintype.sum_bool]
    by_cases hP : P l <;> simp [hP] <;> ring
  simp_rw [e2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma upper_tail {L : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : Fin L → Prop) [DecidablePred P]
    (a t : ℝ) (ht : 0 ≤ t) :
    ∑ h : Fin L → Bool, (if a ≤ ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)
      then hitProb η h else 0) ≤
      Real.exp (-t * a) * (1 - η + η * Real.exp t) ^ (Finset.univ.filter fun l => P l).card := by
  rw [← mgf η t P, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have hP := hitProb_nonneg h0 h1 h
  split_ifs with hc
  · have : 1 ≤ Real.exp (-t * a) * Real.exp (t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    nlinarith
  · positivity

lemma dq_eq (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    dq q l = (l * log l + (1 - l) * log (1 - l) - l * log q - (1 - l) * log (1 - q)) / log 2 := by
  unfold dq logb
  by_cases h0 : l = 0
  · subst h0; simp
  by_cases h1 : 1 - l = 0
  · rw [h1]; simp
    have : l = 1 := by linarith
    subst this; simp
  rw [log_div h0 hq0.ne', log_div h1 (by linarith)]
  ring

/-- `C(n,w) ≤ 2^{nH(w/n)}` for every `w ≤ n`. -/
lemma choose_le (n : ℕ) (hn : 1 ≤ n) (w : ℕ) (hw : w ≤ n) :
    (n.choose w : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((w : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) / 2 →
      (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) := by
    intro k hk1 hk2
    obtain ⟨-, h2, h3⟩ := (lemma_4 n hn).2.2.1 k hk1 hk2
    exact h2.trans h3
  by_cases hw0 : w = 0
  · subst hw0; simp [H2, Real.binEntropy_zero]
  by_cases hwn : w = n
  · subst hwn
    rw [Nat.choose_self, div_self hn0.ne']
    simp [H2, Real.binEntropy_one]
  by_cases hw2 : (w : ℝ) ≤ (n : ℝ) / 2
  · exact key w (by omega) hw2
  · push_neg at hw2
    rw [← Nat.choose_symm hw]
    have h1 : 1 ≤ n - w := by omega
    have hcast : ((n - w : ℕ) : ℝ) = (n : ℝ) - w := by push_cast [Nat.cast_sub hw]; ring
    have h2 : ((n - w : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by rw [hcast]; linarith
    refine (key (n - w) h1 h2).trans (le_of_eq ?_)
    congr 2
    rw [hcast]
    unfold H2
    rw [show ((n : ℝ) - w) / n = 1 - (w : ℝ) / n by field_simp, Real.binEntropy_one_sub]

/-- `p^w (1-p)^{n-w} = 2^{-n(H(w/n) + D(w/n‖p))}`. -/
lemma pow_eq (n : ℕ) (hn : 1 ≤ n) (w : ℕ) (hw : w ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ w * (1 - p) ^ (n - w) =
      (2 : ℝ) ^ (-((n : ℝ) * (H2 ((w : ℝ) / n) + dq p ((w : ℝ) / n)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x := (w : ℝ) / n with hx
  have hsum : H2 x + dq p x = (-(x * Real.log p) - (1 - x) * Real.log (1 - p)) / Real.log 2 := by
    rw [dq_eq p x hp0 hp1]
    unfold H2 Real.binEntropy
    rw [← add_div]
    congr 1
    simp only [Real.negMulLog, Real.log_inv]
    ring
  rw [hsum]
  have hxn : (n : ℝ) * x = w := by rw [hx]; field_simp
  have h1n : (n : ℝ) * (1 - x) = ((n - w : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, hxn]; push_cast [Nat.cast_sub hw]; ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e : Real.log 2 * -((n : ℝ) * ((-(x * Real.log p) - (1 - x) * Real.log (1 - p)) / Real.log 2)) =
      (n * x) * Real.log p + (n * (1 - x)) * Real.log (1 - p) := by
    field_simp; ring
  rw [e, hxn, h1n, Real.exp_add, ← Real.log_rpow hp0, ← Real.log_rpow (by linarith),
    Real.exp_log (Real.rpow_pos_of_pos hp0 _), Real.exp_log (Real.rpow_pos_of_pos (by linarith) _),
    Real.rpow_natCast, Real.rpow_natCast]

/-- `C(n,w) p^w (1-p)^{n-w} ≤ 2^{-nD(w/n‖p)}`. -/
lemma binom_le (n : ℕ) (hn : 1 ≤ n) (w : ℕ) (hw : w ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (n.choose w : ℝ) * (p ^ w * (1 - p) ^ (n - w)) ≤
      (2 : ℝ) ^ (-((n : ℝ) * dq p ((w : ℝ) / n))) := by
  rw [pow_eq n hn w hw p hp0 hp1]
  calc (n.choose w : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (H2 ((w : ℝ) / n) + dq p ((w : ℝ) / n))))
      ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((w : ℝ) / n)) *
          (2 : ℝ) ^ (-((n : ℝ) * (H2 ((w : ℝ) / n) + dq p ((w : ℝ) / n)))) :=
        mul_le_mul_of_nonneg_right (choose_le n hn w hw) (by positivity)
    _ = (2 : ℝ) ^ (-((n : ℝ) * dq p ((w : ℝ) / n))) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

lemma exp2neg_coe (x : ℝ) : exp2neg (x : EReal) = (2 : ℝ) ^ (-x) := by
  unfold exp2neg
  rw [if_neg (EReal.coe_ne_top x), EReal.toReal_coe]

lemma exp2neg_nonneg (x : EReal) : 0 ≤ exp2neg x := by
  unfold exp2neg; split_ifs
  · exact le_rfl
  · positivity

lemma natE (n : ℕ) (x : ℝ) : (n : EReal) * (x : EReal) = (((n : ℝ) * x : ℝ) : EReal) := by
  rw [EReal.coe_mul]; rfl

/-- The Chernoff bound for the binomial upper tail. -/
lemma chernoff (n : ℕ) (hn : 1 ≤ n) (a p : ℝ) (hp0 : 0 < p) (hpa : p ≤ a) (ha1 : a ≤ 1)
    (hp1 : p < 1) :
    ∑ e : Bits n, (if Nat.floor (a * n) < weight e then hitProb p e else 0) ≤
      exp2neg ((n : EReal) * klB a p) := by
  rw [klB_eq a p hp0 hp1, natE, exp2neg_coe]
  rcases eq_or_lt_of_le ha1 with ha | ha
  · -- `a = 1`: the tail is empty
    subst ha
    have : ∀ e : Bits n, ¬ (Nat.floor (1 * (n : ℝ)) < weight e) := by
      intro e
      rw [one_mul, Nat.floor_natCast]
      have := weight_le e
      omega
    simp only [this, if_false, Finset.sum_const_zero]
    positivity
  · have ha0 : 0 < a := lt_of_lt_of_le hp0 hpa
    set t := Real.log (a * (1 - p) / (p * (1 - a))) with ht
    have hq : 1 ≤ a * (1 - p) / (p * (1 - a)) := by
      rw [le_div_iff₀ (mul_pos hp0 (by linarith))]; nlinarith
    have ht0 : 0 ≤ t := Real.log_nonneg hq
    have hexp : Real.exp t = a * (1 - p) / (p * (1 - a)) := Real.exp_log (by linarith)
    have htail := upper_tail hp0.le hp1.le (fun _ : Fin n => True) (a * n) t ht0
    have hw : ∀ e : Bits n, ((Finset.univ.filter fun l => e l = true ∧ True).card : ℝ) =
        (weight e : ℝ) := by intro e; unfold weight; simp
    have hcard : (Finset.univ.filter fun _ : Fin n => True).card = n := by simp
    simp_rw [hw] at htail
    rw [hcard] at htail
    have hle : ∑ e : Bits n, (if Nat.floor (a * n) < weight e then hitProb p e else 0) ≤
        ∑ e : Bits n, (if a * n ≤ (weight e : ℝ) then hitProb p e else 0) := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have := Nat.lt_floor_add_one (a * n)
        have h1' : ((Nat.floor (a * n) : ℕ) : ℝ) + 1 ≤ (weight e : ℝ) := by exact_mod_cast h1
        linarith
      · exact hitProb_nonneg hp0.le hp1.le e
      · exact le_rfl
    refine hle.trans (htail.trans (le_of_eq ?_))
    rw [hexp]
    have h1a : 0 < 1 - a := by linarith
    have h1p : 0 < 1 - p := by linarith
    have e1 : 1 - p + p * (a * (1 - p) / (p * (1 - a))) = (1 - p) / (1 - a) := by
      field_simp; ring
    rw [e1, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log
      (by positivity : (0 : ℝ) < ((1 - p) / (1 - a)) ^ n), ← Real.exp_add]
    congr 1
    rw [Real.log_pow, ht, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul ha0.ne' h1p.ne',
      Real.log_mul hp0.ne' h1a.ne']
    unfold dq logb
    rw [Real.log_div ha0.ne' hp0.ne', Real.log_div h1a.ne' h1p.ne']
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    ring

lemma two_coe (y : ℝ) : (2 : EReal) * (y : EReal) = ((2 * y : ℝ) : EReal) := by
  rw [EReal.coe_mul]; rfl

/-- A high-weight `Z` expectation is controlled by the decay rate `b(n)`. -/
lemma zexp_le {n : ℕ} (hn : 1 ≤ n) (Θ : Bits n → ℂ) (r rs : ℕ) (a : Bits n)
    (ha : 2 * r < weight a ∧ weight a ≤ min (2 * rs) n) :
    ‖ip Θ (zStr a *ᵥ Θ)‖ ^ 2 ≤ exp2neg ((n : EReal) * (2 * bDecay Θ r rs)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold bDecay
  dsimp only
  have hS : (Finset.univ.filter fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rs) n).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  rw [dif_pos hS]
  have hmemS : a ∈ (Finset.univ.filter fun a : Bits n => 2 * r < weight a ∧
      weight a ≤ min (2 * rs) n) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  have hfa := Finset.le_sup' (fun a => ‖ip Θ (zStr a *ᵥ Θ)‖) hmemS
  set M := (Finset.univ.filter fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rs) n).sup' hS
    (fun a => ‖ip Θ (zStr a *ᵥ Θ)‖) with hM
  have h0 : 0 ≤ ‖ip Θ (zStr a *ᵥ Θ)‖ := norm_nonneg _
  split_ifs with hM0
  · have h2 : (2 : EReal) * ⊤ = ⊤ := EReal.mul_top_of_pos (by norm_num)
    have hnE : (0 : EReal) < (n : EReal) := by
      rw [← EReal.coe_natCast]; exact EReal.coe_pos.mpr hn0
    rw [h2, EReal.mul_top_of_pos hnE]
    unfold exp2neg; rw [if_pos rfl]
    have : ‖ip Θ (zStr a *ᵥ Θ)‖ = 0 := le_antisymm (by rw [← hM0]; exact hfa) h0
    rw [this]; norm_num
  · have hMpos : 0 < M := lt_of_le_of_ne (h0.trans hfa) (Ne.symm hM0)
    rw [two_coe, natE, exp2neg_coe]
    have e : -((n : ℝ) * (2 * (-Real.logb 2 M / n))) = Real.logb 2 M * 2 := by
      field_simp
    rw [e, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hMpos,
      Real.rpow_two]
    nlinarith

lemma card_le_w {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a ≤ k).card = Mr n k := by
  unfold Mr
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Bits n => weight a)
    (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    have := card_weight (n := n) j
    rw [← Nat.cast_inj (R := ℝ)] at this ⊢
    rw [← this]
    congr 2
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    omega
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

/-- `E₀` is a real number below every `D(λ‖p) − H̄(λ)` on the interval. -/
lemma E0_real (p α αseq : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hα0 : 0 ≤ α) (hle : α ≤ αseq)
    (h1 : αseq ≤ 1) :
    ∃ E : ℝ, E0 p α αseq = (E : EReal) ∧ ∀ l ∈ Set.Icc α αseq, E ≤ dq p l - Hbar l := by
  obtain ⟨⟨hmem, hmin⟩, -⟩ := lemma_22 p α αseq hp0 hp1 hα0 hle h1
  set lm := min (max (Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))) α) αseq with hlm
  have hG : ∀ l, klB l p - ((Hbar l : ℝ) : EReal) = ((dq p l - Hbar l : ℝ) : EReal) := by
    intro l; rw [klB_eq l p hp0 (by linarith), ← EReal.coe_sub]
  refine ⟨dq p lm - Hbar lm, ?_, ?_⟩
  · unfold E0
    apply le_antisymm
    · have := iInf₂_le (f := fun l (_ : l ∈ Set.Icc α αseq) => klB l p - ((Hbar l : ℝ) : EReal)) lm hmem
      rw [hG] at this; exact this
    · apply le_iInf₂
      intro l hl
      have := hmin l hl
      simp only at this
      rw [hG, hG] at this
      rw [hG]; exact this
  · intro l hl
    have := hmin l hl
    simp only at this
    rw [hG, hG] at this
    exact EReal.coe_le_coe_iff.mp this

lemma bDecay_cases {n : ℕ} (Θ : Bits n → ℂ) (r rseq : ℕ) :
    bDecay Θ r rseq = ⊤ ∨ ∃ x : ℝ, bDecay Θ r rseq = (x : EReal) := by
  unfold bDecay
  dsimp only
  split_ifs
  · left; rfl
  · right; exact ⟨_, rfl⟩
  · left; rfl

/-- One weight class of the middle sum. -/
lemma w_bound (n : ℕ) (hn1 : 1 ≤ n) (α αseq peff X E : ℝ) (hp0 : 0 < peff) (hplt1 : peff < 1)
    (hX0 : 0 ≤ X) (hαs : 0 ≤ αseq)
    (hEle : ∀ l ∈ Set.Icc α αseq, E ≤ dq peff l - Hbar l) (w : ℕ) (hwn : w ≤ n)
    (hc1 : Nat.floor (α * n) < w) (hc2 : w ≤ Nat.floor (αseq * n)) :
    (n.choose w : ℝ) * (peff ^ w * (1 - peff) ^ (n - w) * (4 * (Mr n w : ℝ) * X)) ≤
      4 * (X * (2 : ℝ) ^ (-((n : ℝ) * E))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb := binom_le n hn1 w hwn peff hp0 hplt1
  have hM := (lemma_4 n hn1).2.2.2 w hwn
  have hl1 : α ≤ (w : ℝ) / n := by
    rw [le_div_iff₀ hn0]
    have := Nat.lt_floor_add_one (α * n)
    have h' : ((Nat.floor (α * n) : ℕ) : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hc1
    linarith
  have hl2 : (w : ℝ) / n ≤ αseq := by
    rw [div_le_iff₀ hn0]
    have := Nat.floor_le (a := αseq * n) (mul_nonneg hαs (Nat.cast_nonneg n))
    have h' : (w : ℝ) ≤ ((Nat.floor (αseq * n) : ℕ) : ℝ) := by exact_mod_cast hc2
    linarith
  have hE' := hEle ((w : ℝ) / n) ⟨hl1, hl2⟩
  have hexp : (2 : ℝ) ^ (-((n : ℝ) * dq peff ((w : ℝ) / n))) *
      (2 : ℝ) ^ ((n : ℝ) * Hbar ((w : ℝ) / n)) ≤ (2 : ℝ) ^ (-((n : ℝ) * E)) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (n : ℝ) * E ≤ (n : ℝ) * (dq peff ((w : ℝ) / n) - Hbar ((w : ℝ) / n)) :=
      mul_le_mul_of_nonneg_left hE' hn0.le
    linarith
  have h4X : 0 ≤ 4 * X := by linarith
  have hC : 0 ≤ (n.choose w : ℝ) * (peff ^ w * (1 - peff) ^ (n - w)) := by
    have : 0 ≤ 1 - peff := by linarith
    positivity
  calc (n.choose w : ℝ) * (peff ^ w * (1 - peff) ^ (n - w) * (4 * (Mr n w : ℝ) * X))
      = 4 * X * ((n.choose w : ℝ) * (peff ^ w * (1 - peff) ^ (n - w))) * (Mr n w : ℝ) := by
        ring
    _ ≤ 4 * X * (2 : ℝ) ^ (-((n : ℝ) * dq peff ((w : ℝ) / n))) *
        (2 : ℝ) ^ ((n : ℝ) * Hbar ((w : ℝ) / n)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hb h4X) hM (Nat.cast_nonneg _)
        exact mul_nonneg h4X (by positivity)
    _ = 4 * X * ((2 : ℝ) ^ (-((n : ℝ) * dq peff ((w : ℝ) / n))) *
        (2 : ℝ) ^ ((n : ℝ) * Hbar ((w : ℝ) / n))) := by ring
    _ ≤ 4 * X * (2 : ℝ) ^ (-((n : ℝ) * E)) := mul_le_mul_of_nonneg_left hexp h4X
    _ = 4 * (X * (2 : ℝ) ^ (-((n : ℝ) * E))) := by ring

/-- The middle sum of the failure probability. -/
lemma mid_bound (n : ℕ) (hn1 : 1 ≤ n) (α αseq peff X E : ℝ) (hp0 : 0 < peff) (hplt1 : peff < 1)
    (hX0 : 0 ≤ X) (hαs : 0 ≤ αseq)
    (hEle : ∀ l ∈ Set.Icc α αseq, E ≤ dq peff l - Hbar l) :
    ∑ e : Bits n, peff ^ weight e * (1 - peff) ^ (n - weight e) *
      (if Nat.floor (α * n) < weight e ∧ weight e ≤ Nat.floor (αseq * n) then
        4 * (Mr n (weight e) : ℝ) * X else 0) ≤
      4 * n * (X * (2 : ℝ) ^ (-((n : ℝ) * E))) := by
  rw [← sum_weight (n := n) (fun w => peff ^ w * (1 - peff) ^ (n - w) *
    (if Nat.floor (α * n) < w ∧ w ≤ Nat.floor (αseq * n) then 4 * (Mr n w : ℝ) * X else 0))]
  have hw : ∀ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (peff ^ w * (1 - peff) ^ (n - w) *
      (if Nat.floor (α * n) < w ∧ w ≤ Nat.floor (αseq * n) then 4 * (Mr n w : ℝ) * X else 0)) ≤
      (if Nat.floor (α * n) < w ∧ w ≤ Nat.floor (αseq * n) then
        4 * (X * (2 : ℝ) ^ (-((n : ℝ) * E))) else 0) := by
    intro w hw
    have hwn : w ≤ n := by simp at hw; omega
    split_ifs with hc
    · exact w_bound n hn1 α αseq peff X E hp0 hplt1 hX0 hαs hEle w hwn hc.1 hc.2
    · simp
  refine (Finset.sum_le_sum hw).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range (n + 1)).filter fun w =>
      Nat.floor (α * n) < w ∧ w ≤ Nat.floor (αseq * n)).card ≤ n := by
    calc ((Finset.range (n + 1)).filter fun w =>
          Nat.floor (α * n) < w ∧ w ≤ Nat.floor (αseq * n)).card
        ≤ (Finset.Icc 1 n).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_range] at hw
          simp only [Finset.mem_Icc]
          omega
      _ = n := by simp
  have hcard' : (((Finset.range (n + 1)).filter fun w =>
      Nat.floor (α * n) < w ∧ w ≤ Nat.floor (αseq * n)).card : ℝ) ≤ n := by
    exact_mod_cast hcard
  have : 0 ≤ 4 * (X * (2 : ℝ) ^ (-((n : ℝ) * E))) := by
    have : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * E)) := by positivity
    nlinarith
  nlinarith

lemma fin_eq {n : ℕ} (hn1 : 1 ≤ n) (Θs : Bits n → ℂ) (r rs : ℕ) (E : ℝ) :
    exp2neg ((n : EReal) * (2 * bDecay Θs r rs + (E : EReal))) =
      exp2neg ((n : EReal) * (2 * bDecay Θs r rs)) * (2 : ℝ) ^ (-((n : ℝ) * E)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnE : (0 : EReal) < (n : EReal) := by
    rw [← EReal.coe_natCast]; exact EReal.coe_pos.mpr hn0
  rcases bDecay_cases Θs r rs with hb | ⟨y, hy⟩
  · rw [hb, EReal.mul_top_of_pos (by norm_num : (0 : EReal) < 2), EReal.top_add_coe,
      EReal.mul_top_of_pos hnE]
    unfold exp2neg; simp
  · rw [hy, two_coe, ← EReal.coe_add, natE, natE, exp2neg_coe, exp2neg_coe,
      ← Real.rpow_add (by norm_num)]
    congr 1; ring

end L17

/-- **Lemma 17** (Bound on the failure probability from the high-weight `Z` expectations;
arXiv:2609.31596v1, Lemma 17, p. 52). Suppose the seed state satisfies the EOC (A2) for `r = ⌊αn⌋`
errors with a constant `α ∈ (0, 1/2]`, and let `0 < p_eff ≤ min{α_seq, 1/2}`. Then
`p_fail ≤ 4n 2^{−n(2b(n)+E₀)} + 2^{−nD(α_seq‖p_eff)}` (C22), where
`E₀ = min_{λ∈[α,α_seq]} (D(λ‖p_eff) − H̄(λ))` equals `D(α‖p_eff) − H(α)` if
`p_eff ≤ α²/(α² + (1−α)²)`, `D(α_seq‖p_eff) − H(α_seq)` if `p_eff ≥ α_seq²/(α_seq² + (1−α_seq)²)`,
and `−log₂(1 + 2√(p_eff(1−p_eff)))` otherwise (C23).
Standing assumptions of App. C (PDF 48): `α_seq ∈ (α, 1]`, `r_seq = ⌊α_seq n⌋`,
`n ≥ 1/(α_seq − α)`; the seed is a unit vector and the test order is admissible. -/
theorem solution {n : ℕ} (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hαs0 : α < αseq)
    (hαs1 : αseq ≤ 1) (hn : 1 / (αseq - α) ≤ (n : ℝ)) (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs)
    (hEOC : EOC Θs (Nat.floor (α * n))) (ord : List (Bits n))
    (hord : AdmissibleOrder n (Nat.floor (αseq * n)) ord) (peff : ℝ) (hp0 : 0 < peff)
    (hp1 : peff ≤ min αseq (1 / 2)) :
    pfail Θs ord peff ≤
      4 * n * exp2neg ((n : EReal) * (2 * bDecay Θs (Nat.floor (α * n)) (Nat.floor (αseq * n)) +
        E0 peff α αseq)) + exp2neg ((n : EReal) * klB αseq peff) ∧
    E0 peff α αseq =
      (if peff ≤ α ^ 2 / (α ^ 2 + (1 - α) ^ 2) then klB α peff - ((H2 α : ℝ) : EReal)
      else if αseq ^ 2 / (αseq ^ 2 + (1 - αseq) ^ 2) ≤ peff then
        klB αseq peff - ((H2 αseq : ℝ) : EReal)
      else ((-Real.logb 2 (1 + 2 * Real.sqrt (peff * (1 - peff))) : ℝ) : EReal)) := by
  have hgap : 0 < αseq - α := by linarith
  have hn1' : (1 : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ 1 / (αseq - α) := by rw [le_div_iff₀ hgap]; linarith
    linarith
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  have hp12 : peff ≤ 1 / 2 := le_trans hp1 (min_le_right _ _)
  have hpas : peff ≤ αseq := le_trans hp1 (min_le_left _ _)
  have hplt1 : peff < 1 := by linarith
  set r := Nat.floor (α * n) with hr
  set rs := Nat.floor (αseq * n) with hrs
  have hrrs : r ≤ rs := Nat.floor_le_floor (by nlinarith)
  have hrsn : rs ≤ n := by
    have := Nat.floor_le_floor (a := αseq * n) (b := (n : ℝ)) (by nlinarith)
    rwa [Nat.floor_natCast] at this
  have h16 := lemma_16 Θs r rs hrrs hrsn hEOC ord hord
  obtain ⟨E, hE, hEle⟩ := L17.E0_real peff α αseq hp0 hp12 hα0.le hαs0.le hαs1
  obtain ⟨hnd, hmem, hpw⟩ := hord
  refine ⟨?_, ?_⟩
  · set X := exp2neg ((n : EReal) * (2 * bDecay Θs r rs)) with hX
    have hX0 : 0 ≤ X := L17.exp2neg_nonneg _
    -- the per-pattern bound from Lemma 16
    have hterm : ∀ e : Bits n, misProb Θs ord e ≤
        (if weight e ≤ r then 0 else if weight e ≤ rs then 4 * (Mr n (weight e) : ℝ) * X else 1) := by
      intro e
      obtain ⟨c1, c2, c3⟩ := h16 e
      split_ifs with h1 h2
      · exact c1 h1
      · refine (c2 (by omega) h2).trans ?_
        have he : e ∈ ord := (hmem e).mpr h2
        have hpt : ∀ e' : Bits n, (if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e ∧
            2 * r < weight (xorB e e') then ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0) ≤
            (if weight e' ≤ weight e then X else 0) := by
          intro e'
          split_ifs with hc hw
          · apply L17.zexp_le hn1 Θs r rs (xorB e e')
            refine ⟨hc.2.2, le_min ?_ ?_⟩
            · have h1 : weight (xorB e e') ≤ weight e + weight e' := by
                unfold weight
                calc (Finset.univ.filter fun i => xorB e e' i = true).card
                    ≤ ((Finset.univ.filter fun i => e i = true) ∪
                        (Finset.univ.filter fun i => e' i = true)).card := by
                      apply Finset.card_le_card
                      intro i hi
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_union] at hi ⊢
                      unfold xorB at hi
                      cases ha : e i <;> cases hb : e' i <;> simp_all
                  _ ≤ _ := Finset.card_union_le _ _
              omega
            · exact L17.weight_le _
          · exfalso; apply hw
            have hK := List.idxOf_lt_length_of_mem he
            have hK' := List.idxOf_lt_length_of_mem hc.1
            have := hpw.rel_get_of_lt (a := ⟨ord.idxOf e', hK'⟩) (b := ⟨ord.idxOf e, hK⟩) hc.2.1
            simp only [List.get_eq_getElem, List.getElem_idxOf] at this
            exact this
          · positivity
          · exact le_rfl
        calc 4 * ∑ e' : Bits n, (if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e ∧
              2 * r < weight (xorB e e') then ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0)
            ≤ 4 * ∑ e' : Bits n, (if weight e' ≤ weight e then X else 0) := by
              apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e' _ => hpt e') (by norm_num)
          _ = 4 * (Mr n (weight e) : ℝ) * X := by
              rw [← Finset.sum_filter, Finset.sum_const, L17.card_le_w, nsmul_eq_mul]; ring
      · exact c3 (by omega)
    -- the weight distribution
    have hpe : ∀ e : Bits n, 0 ≤ peff ^ weight e * (1 - peff) ^ (n - weight e) := by
      intro e; have : 0 ≤ 1 - peff := by linarith
      positivity
    unfold pfail
    have hsplit : ∀ e : Bits n, peff ^ weight e * (1 - peff) ^ (n - weight e) * misProb Θs ord e ≤
        peff ^ weight e * (1 - peff) ^ (n - weight e) *
          (if r < weight e ∧ weight e ≤ rs then 4 * (Mr n (weight e) : ℝ) * X else 0) +
        (if rs < weight e then hitProb peff e else 0) := by
      intro e
      refine (mul_le_mul_of_nonneg_left (hterm e) (hpe e)).trans (le_of_eq ?_)
      unfold hitProb
      by_cases h1 : weight e ≤ r
      · have h2 : ¬ (r < weight e ∧ weight e ≤ rs) := by omega
        have h3 : ¬ (rs < weight e) := by omega
        rw [if_pos h1, if_neg h2, if_neg h3]; ring
      · by_cases h2 : weight e ≤ rs
        · have h3 : r < weight e ∧ weight e ≤ rs := ⟨by omega, h2⟩
          have h4 : ¬ (rs < weight e) := by omega
          rw [if_neg h1, if_pos h2, if_pos h3, if_neg h4]; ring
        · have h3 : ¬ (r < weight e ∧ weight e ≤ rs) := by omega
          have h4 : rs < weight e := by omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; ring
    refine (Finset.sum_le_sum fun e _ => hsplit e).trans ?_
    rw [Finset.sum_add_distrib]
    have hch := L17.chernoff n hn1 αseq peff hp0 hpas hαs1 hplt1
    -- the middle sum, grouped by weight
    have hmid := L17.mid_bound n hn1 α αseq peff X E hp0 hplt1 hX0 (by linarith) hEle
    have hfin := L17.fin_eq hn1 Θs r rs E
    rw [← hE] at hfin
    rw [hfin]
    linarith
  · -- the explicit form of `E₀` (Lemma 22)
    have h22 := (lemma_22 peff α αseq hp0 hp12 hα0.le hαs0.le hαs1).2
    simp only at h22
    unfold E0
    rw [h22]
    have hHα : Hbar α = H2 α := by unfold Hbar; rw [min_eq_left hα1]
    split_ifs with c1 c2
    · rw [hHα]
    · have has12 : αseq ≤ 1 / 2 := by
        by_contra hc
        push_neg at hc
        have hden : 0 < αseq ^ 2 + (1 - αseq) ^ 2 := by positivity
        have : 1 / 2 < αseq ^ 2 / (αseq ^ 2 + (1 - αseq) ^ 2) := by
          rw [lt_div_iff₀ hden]; nlinarith
        linarith
      have hHs : Hbar αseq = H2 αseq := by unfold Hbar; rw [min_eq_left has12]
      rw [hHs]
    · rfl

