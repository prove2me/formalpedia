-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.Supplement.few_high_value_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:29.014372+00:00
-- url     : https://prove2.me/submissions/b0c1037a-539c-4e2a-a115-f6d6466af7c3

import Definitions.hex_d4.hex_df.Def_RandomStreamCI_CodeIntersection_Supplement_Agreement
import Definitions.hex_54.hex_08.Def_RandomStreamCI_CodeIntersection_Supplement_Potential

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L25

lemma weights_nonneg {α : Type*} (p : PMF α) (x : α) : 0 ≤ weights p x := ENNReal.toReal_nonneg

lemma weights_sum {α : Type*} [Fintype α] (p : PMF α) : ∑ x, weights p x = 1 := by
  unfold weights
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x)]
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [h]; simp

lemma weights_le_one {α : Type*} [Fintype α] (p : PMF α) (x : α) : weights p x ≤ 1 := by
  rw [← weights_sum p]
  exact Finset.single_le_sum (fun y _ => weights_nonneg p y) (Finset.mem_univ x)

lemma eventMass_nonneg {α : Type*} [Fintype α] (p : PMF α) (E : α → Prop) :
    0 ≤ eventMass (weights p) E := by
  unfold eventMass
  exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [weights_nonneg])

lemma eventMass_le_one {α : Type*} [Fintype α] (p : PMF α) (E : α → Prop) :
    eventMass (weights p) E ≤ 1 := by
  unfold eventMass
  rw [← weights_sum p]
  exact Finset.sum_le_sum (fun x _ => by split_ifs <;> simp [weights_nonneg])

lemma eventMass_mono {α : Type*} [Fintype α] (p : PMF α) {E F : α → Prop}
    (h : ∀ x, E x → F x) : eventMass (weights p) E ≤ eventMass (weights p) F := by
  unfold eventMass
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hE : E x
  · rw [if_pos hE, if_pos (h x hE)]
  · rw [if_neg hE]; split_ifs <;> simp [weights_nonneg]

/-- Min-entropy gives a pointwise bound on the weights. -/
lemma pointwise_bound {α : Type*} [Fintype α] (p : PMF α) (h : ℝ)
    (hh : h ≤ minEntropy (weights p)) (x : α) : weights p x ≤ (2:ℝ) ^ (-h) := by
  by_cases hx : weights p x = 0
  · rw [hx]; positivity
  have hpos : 0 < weights p x := lt_of_le_of_ne (weights_nonneg p x) (Ne.symm hx)
  have hmem : log₂ (1 / weights p x) ∈
      {h : ℝ | ∃ x, 0 < weights p x ∧ h = log₂ (1 / weights p x)} := ⟨x, hpos, rfl⟩
  have hbdd : BddBelow {h : ℝ | ∃ x, 0 < weights p x ∧ h = log₂ (1 / weights p x)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    unfold log₂
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hy]; simpa using weights_le_one p y
  have h1 : minEntropy (weights p) ≤ log₂ (1 / weights p x) := csInf_le hbdd hmem
  have h2 : h ≤ Real.logb 2 (1 / weights p x) := le_trans hh h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)] at h2
  rw [Real.rpow_neg (by norm_num), le_inv_comm₀ hpos (by positivity)]
  simpa [one_div] using h2

/-- Transfer of event probabilities to the uniform count. -/
lemma mass_le_count {α : Type*} [Fintype α] (p : PMF α) (h : ℝ)
    (hh : h ≤ minEntropy (weights p)) (E : α → Prop) :
    eventMass (weights p) E ≤ (2:ℝ) ^ (-h) * ((Finset.univ.filter E).card : ℝ) := by
  unfold eventMass
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum (fun x _ => ?_)
  split_ifs
  · simpa using pointwise_bound p h hh x
  · rfl

/-- Hoeffding-type bound for weighted sums of uniform bits, as a count. -/
lemma hoeffding_count {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (t W : ℝ)
    (ht : 0 < t) (hW : 0 < W) (hWle : ∑ u, w u ^ 2 ≤ W) :
    ((Finset.univ.filter (fun x : ι → Bool =>
        t ≤ ∑ u, w u * ((if x u then (1:ℝ) else 0) - 1/2))).card : ℝ)
      ≤ 2 ^ (Fintype.card ι) * Real.exp (-(2 * t^2 / W)) := by
  set Y : (ι → Bool) → ℝ := fun x => ∑ u, w u * ((if x u then (1:ℝ) else 0) - 1/2) with hY
  set l : ℝ := 4 * t / W with hl
  have hl0 : 0 < l := by positivity
  have key : ∀ x : ι → Bool, (if t ≤ Y x then (1:ℝ) else 0) ≤ Real.exp (l * (Y x - t)) := by
    intro x
    split_ifs with h
    · apply Real.one_le_exp
      exact mul_nonneg hl0.le (by linarith)
    · exact (Real.exp_pos _).le
  have hcount : ((Finset.univ.filter (fun x : ι → Bool => t ≤ Y x)).card : ℝ)
      = ∑ x : ι → Bool, (if t ≤ Y x then (1:ℝ) else 0) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
  have hprod : ∑ x : ι → Bool, Real.exp (l * Y x)
      = ∏ u, (Real.exp (l * w u / 2) + Real.exp (-(l * w u / 2))) := by
    have : ∀ x : ι → Bool, Real.exp (l * Y x)
        = ∏ u, Real.exp (l * (w u * ((if x u then (1:ℝ) else 0) - 1/2))) := by
      intro x
      rw [← Real.exp_sum, hY, Finset.mul_sum]
    simp_rw [this]
    rw [show (∑ x : ι → Bool, ∏ u, Real.exp (l * (w u * ((if x u then (1:ℝ) else 0) - 1/2))))
        = ∏ u, ∑ b : Bool, Real.exp (l * (w u * ((if b then (1:ℝ) else 0) - 1/2))) from
        (Fintype.prod_sum (fun u (b : Bool) =>
          Real.exp (l * (w u * ((if b then (1:ℝ) else 0) - 1/2))))).symm]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    congr 1 <;> congr 1 <;> ring
  have hfac : ∀ u, Real.exp (l * w u / 2) + Real.exp (-(l * w u / 2))
      ≤ 2 * Real.exp (l^2 * w u ^ 2 / 8) := by
    intro u
    have h1 := Real.cosh_le_exp_half_sq (l * w u / 2)
    rw [Real.cosh_eq] at h1
    have : (l * w u / 2) ^ 2 / 2 = l^2 * w u ^ 2 / 8 := by ring
    rw [this] at h1
    linarith
  have hbound : ∏ u, (Real.exp (l * w u / 2) + Real.exp (-(l * w u / 2)))
      ≤ 2 ^ (Fintype.card ι) * Real.exp (l^2 * W / 8) := by
    calc ∏ u, (Real.exp (l * w u / 2) + Real.exp (-(l * w u / 2)))
        ≤ ∏ u, (2 * Real.exp (l^2 * w u ^ 2 / 8)) :=
          Finset.prod_le_prod (fun u _ => by positivity) (fun u _ => hfac u)
      _ = 2 ^ (Fintype.card ι) * Real.exp (l^2 * (∑ u, w u ^ 2) / 8) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
          congr 2
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ 2 ^ (Fintype.card ι) * Real.exp (l^2 * W / 8) := by
          gcongr
  rw [show (Finset.univ.filter (fun x : ι → Bool =>
        t ≤ ∑ u, w u * ((if x u then (1:ℝ) else 0) - 1/2))) =
        (Finset.univ.filter (fun x : ι → Bool => t ≤ Y x)) from rfl, hcount]
  calc ∑ x : ι → Bool, (if t ≤ Y x then (1:ℝ) else 0)
      ≤ ∑ x : ι → Bool, Real.exp (l * (Y x - t)) := Finset.sum_le_sum (fun x _ => key x)
    _ = Real.exp (-(l * t)) * ∑ x : ι → Bool, Real.exp (l * Y x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(l * t)) * (2 ^ (Fintype.card ι) * Real.exp (l^2 * W / 8)) := by
        rw [hprod]; gcongr
    _ = 2 ^ (Fintype.card ι) * Real.exp (-(2 * t^2 / W)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        rw [hl]; field_simp; ring

section codes
variable {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]

lemma mem_wordAddresses (c : Word n Alphabet) (u : Address n Alphabet) :
    u ∈ wordAddresses c ↔ u.2 = c u.1 := by
  unfold wordAddresses
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨u.1, Prod.ext rfl h.symm⟩

lemma card_wordAddresses (c : Word n Alphabet) : (wordAddresses c).card = n := by
  unfold wordAddresses
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_inter_wordAddresses_le (c c' : Word n Alphabet) :
    (wordAddresses c ∩ wordAddresses c').card ≤ (Finset.univ.filter (fun i => c i = c' i)).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_inter, mem_wordAddresses, mem_wordAddresses] at hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [← hu.1, ← hu.2]
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_inter, mem_wordAddresses] at hu hv
    exact Prod.ext huv (by rw [hu.1, hv.1, huv])

/-- The overlap count of two codewords inside `A`. -/
lemma overlap_le (A : Finset (Address n Alphabet)) (c c' : Word n Alphabet) :
    ∑ u : A, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) *
        (if (u : Address n Alphabet) ∈ wordAddresses c' then (1:ℝ) else 0)
      ≤ ((wordAddresses c ∩ wordAddresses c').card : ℝ) := by
  rw [Finset.sum_coe_sort A (fun u => (if u ∈ wordAddresses c then (1:ℝ) else 0) *
        (if u ∈ wordAddresses c' then (1:ℝ) else 0))]
  calc ∑ u ∈ A, (if u ∈ wordAddresses c then (1:ℝ) else 0) *
        (if u ∈ wordAddresses c' then (1:ℝ) else 0)
      ≤ ∑ u ∈ (Finset.univ : Finset (Address n Alphabet)), (if u ∈ wordAddresses c then (1:ℝ) else 0) *
        (if u ∈ wordAddresses c' then (1:ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun u _ _ => by split_ifs <;> norm_num)
    _ = ∑ u ∈ (Finset.univ : Finset (Address n Alphabet)),
          (if u ∈ wordAddresses c ∩ wordAddresses c' then (1:ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases h1 : u ∈ wordAddresses c <;> by_cases h2 : u ∈ wordAddresses c' <;>
          simp [h1, h2, Finset.mem_inter]
    _ = ((wordAddresses c ∩ wordAddresses c').card : ℝ) := by
        rw [Finset.sum_boole]
        congr 2
        ext u; simp

lemma observedCount_eq (A : Finset (Address n Alphabet)) (c : Word n Alphabet) :
    (observedCount c A : ℝ) =
      ∑ u : A, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) := by
  rw [Finset.sum_coe_sort A (fun u => if u ∈ wordAddresses c then (1:ℝ) else 0), Finset.sum_boole]
  unfold observedCount
  congr 2
  ext u; simp [Finset.mem_inter, and_comm]

lemma cnt_eq (A : Finset (Address n Alphabet)) (c : Word n Alphabet) (x : A → Bool) :
    ((Finset.univ.filter (fun u : A => (u : Address n Alphabet) ∈ wordAddresses c ∧ x u = true)).card : ℝ)
      = ∑ u : A, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) *
          (if x u then (1:ℝ) else 0) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs <;> simp_all

/-- All r high-value events give a weighted surplus of at least r s. -/
lemma surplus_of_all (A : Finset (Address n Alphabet)) (S : Finset (Word n Alphabet)) (s : ℝ)
    (x : A → Bool) (hx : ∀ c ∈ S, HighValue A c s x) :
    (S.card : ℝ) * s ≤ ∑ u : A,
      ((S.filter (fun c => (u : Address n Alphabet) ∈ wordAddresses c)).card : ℝ) *
        ((if x u then (1:ℝ) else 0) - 1/2) := by
  have h1 : ∀ u : A, ((S.filter (fun c => (u : Address n Alphabet) ∈ wordAddresses c)).card : ℝ) *
        ((if x u then (1:ℝ) else 0) - 1/2) =
        ∑ c ∈ S, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) *
          ((if x u then (1:ℝ) else 0) - 1/2) := by
    intro u
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [show (S.card : ℝ) * s = ∑ c ∈ S, s by rw [Finset.sum_const, nsmul_eq_mul]]
  refine Finset.sum_le_sum (fun c hc => ?_)
  have hv := hx c hc
  unfold HighValue at hv
  rw [cnt_eq A c x, observedCount_eq A c] at hv
  have : ∑ u : A, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) *
        ((if x u then (1:ℝ) else 0) - 1/2)
      = ∑ u : A, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) *
          (if x u then (1:ℝ) else 0)
        - (∑ u : A, (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0)) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  rw [this]; linarith

lemma weight_sq_le (A : Finset (Address n Alphabet)) (C S : Finset (Word n Alphabet)) (d : ℕ)
    (hC : PairwiseAgreement C d) (hSC : S ⊆ C) (hrd : S.card * d ≤ n) :
    ∑ u : A, ((S.filter (fun c => (u : Address n Alphabet) ∈ wordAddresses c)).card : ℝ) ^ 2
      ≤ 2 * S.card * n := by
  set f : A → Word n Alphabet → Word n Alphabet → ℝ := fun u c c' =>
    (if (u : Address n Alphabet) ∈ wordAddresses c then (1:ℝ) else 0) *
      (if (u : Address n Alphabet) ∈ wordAddresses c' then (1:ℝ) else 0) with hf
  have h1 : ∀ u : A, ((S.filter (fun c => (u : Address n Alphabet) ∈ wordAddresses c)).card : ℝ) ^ 2
      = ∑ c ∈ S, ∑ c' ∈ S, f u c c' := by
    intro u
    rw [Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
    rw [hf]; push_cast; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c ∈ S, ∑ u : A, ∑ c' ∈ S, f u c c' ≤ 2 * n := by
    intro c hc
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase S _ hc]
    have hcc : ∑ u : A, f u c c ≤ n := by
      have := overlap_le A c c
      rw [Finset.inter_self, card_wordAddresses] at this
      exact this
    have hcc' : ∀ c' ∈ S.erase c, ∑ u : A, f u c c' ≤ d := by
      intro c' hc'
      have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
      have hc'S : c' ∈ S := Finset.mem_of_mem_erase hc'
      have h3 := overlap_le A c c'
      have h4 := card_inter_wordAddresses_le c c'
      have h5 := hC c (hSC hc) c' (hSC hc'S) (Ne.symm hne)
      have h6 : ((wordAddresses c ∩ wordAddresses c').card : ℝ) ≤ d := by
        have : (wordAddresses c ∩ wordAddresses c').card ≤ d := by omega
        exact_mod_cast this
      exact le_trans h3 h6
    have hsum : ∑ c' ∈ S.erase c, ∑ u : A, f u c c' ≤ n := by
      calc ∑ c' ∈ S.erase c, ∑ u : A, f u c c' ≤ ∑ c' ∈ S.erase c, (d : ℝ) :=
            Finset.sum_le_sum hcc'
        _ = ((S.card - 1 : ℕ) : ℝ) * d := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hc, nsmul_eq_mul]
        _ ≤ n := by
            have : (S.card - 1) * d ≤ n := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hrd
            exact_mod_cast this
    linarith
  calc ∑ c ∈ S, ∑ u : A, ∑ c' ∈ S, f u c c' ≤ ∑ c ∈ S, (2 * n : ℝ) := Finset.sum_le_sum h2
    _ = 2 * S.card * n := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma inter_bound (A : Finset (Address n Alphabet)) (X : PMF (A → Bool))
    (C S : Finset (Word n Alphabet)) (d : ℕ) (hC : PairwiseAgreement C d) (hSC : S ⊆ C)
    (hS1 : 1 ≤ S.card) (hrd : S.card * d ≤ n) (hn : 1 ≤ n) (D s : ℝ) (hs : 0 < s)
    (hX : (A.card : ℝ) - D ≤ minEntropy (weights X)) :
    eventMass (weights X) (fun x => ∀ c ∈ S, HighValue A c s x)
      ≤ (2:ℝ) ^ D * Real.exp (-(S.card * s^2 / n)) := by
  set r := S.card with hr
  set w : A → ℝ := fun u =>
    ((S.filter (fun c => (u : Address n Alphabet) ∈ wordAddresses c)).card : ℝ) with hw
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hS1
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hW : ∑ u, w u ^ 2 ≤ 2 * r * n := weight_sq_le A C S d hC hSC hrd
  have hcnt := hoeffding_count w (r * s) (2 * r * n) (by positivity) (by positivity) hW
  have hmass := mass_le_count X ((A.card : ℝ) - D) hX
      (fun x => (r:ℝ) * s ≤ ∑ u, w u * ((if x u then (1:ℝ) else 0) - 1/2))
  calc eventMass (weights X) (fun x => ∀ c ∈ S, HighValue A c s x)
      ≤ eventMass (weights X)
          (fun x => (r:ℝ) * s ≤ ∑ u, w u * ((if x u then (1:ℝ) else 0) - 1/2)) :=
        eventMass_mono X (fun x hx => surplus_of_all A S s x hx)
    _ ≤ (2:ℝ) ^ (-((A.card : ℝ) - D)) * ((Finset.univ.filter (fun x : A → Bool =>
          (r:ℝ) * s ≤ ∑ u, w u * ((if x u then (1:ℝ) else 0) - 1/2))).card : ℝ) := hmass
    _ ≤ (2:ℝ) ^ (-((A.card : ℝ) - D)) *
          (2 ^ (Fintype.card A) * Real.exp (-(2 * (r * s)^2 / (2 * r * n)))) := by
        gcongr
    _ = (2:ℝ) ^ D * Real.exp (-(r * s^2 / n)) := by
        rw [Fintype.card_coe]
        have e1 : (2:ℝ) ^ (-((A.card : ℝ) - D)) * (2:ℝ) ^ A.card = (2:ℝ) ^ D := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
        have e2 : 2 * ((r:ℝ) * s)^2 / (2 * r * n) = r * s^2 / n := by field_simp
        rw [e2, ← mul_assoc, e1]

end codes

lemma numeric_bound (n d r R : ℕ) (D s : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hn2rd : n ≤ 2 * r * d)
    (hs2 : 9 * (n:ℝ) ≤ s^2) (hD : D ≤ s^2 / (8 * (d : ℝ)))
    (hR : (R:ℝ) ≤ 2 * r / Real.exp (-(s^2 / (4 * (n:ℝ))))) :
    (R.choose r : ℝ) * ((2:ℝ) ^ D * Real.exp (-(r * s^2 / n))) ≤
      Real.exp (-(s^2 / (4 * (n:ℝ)))) := by
  set a := s^2 / (4 * (n:ℝ)) with ha
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha94 : 9/4 ≤ a := by rw [ha, le_div_iff₀ (by positivity)]; linarith
  have h1 : (R.choose r : ℝ) ≤ (R:ℝ)^r / r.factorial := Nat.choose_le_pow_div r R
  have h2 : (r:ℝ)^r / r.factorial ≤ Real.exp r := Real.pow_div_factorial_le_exp _ (by positivity) r
  have hrpos : (0:ℝ) < r := by linarith
  have hfac : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h3 : (R:ℝ)^r / r.factorial = ((R:ℝ)/r)^r * ((r:ℝ)^r / r.factorial) := by
    rw [div_pow]; field_simp
  have h4 : (R:ℝ)/r ≤ 2 * Real.exp a := by
    rw [div_le_iff₀ hrpos]
    calc (R:ℝ) ≤ 2 * r / Real.exp (-a) := hR
      _ = 2 * Real.exp a * r := by rw [Real.exp_neg]; field_simp
  have h5 : ((R:ℝ)/r)^r ≤ (2 * Real.exp a)^r := pow_le_pow_left₀ (by positivity) h4 r
  have h6 : (2 * Real.exp a) = Real.exp (Real.log 2 + a) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hchoose : (R.choose r : ℝ) ≤ Real.exp (r * (Real.log 2 + a) + r) := by
    calc (R.choose r : ℝ) ≤ (R:ℝ)^r / r.factorial := h1
      _ = ((R:ℝ)/r)^r * ((r:ℝ)^r / r.factorial) := h3
      _ ≤ (2 * Real.exp a)^r * Real.exp r := by
          apply mul_le_mul h5 h2 (by positivity) (by positivity)
      _ = Real.exp (r * (Real.log 2 + a) + r) := by
          rw [h6, ← Real.exp_nat_mul, ← Real.exp_add]
  have hDa : D ≤ r * a := by
    calc D ≤ s^2 / (8 * d) := hD
      _ ≤ r * a := by
        rw [ha, div_le_iff₀ (by positivity)]
        have hh : (n:ℝ) ≤ 2 * r * d := by exact_mod_cast hn2rd
        rw [show (r:ℝ) * (s^2 / (4 * n)) * (8 * d) = s^2 * (2 * r * d / n) by field_simp; ring]
        have : 1 ≤ 2 * r * d / (n:ℝ) := by rw [le_div_iff₀ hnR]; linarith
        nlinarith [sq_nonneg s]
  have h2D : (2:ℝ) ^ D ≤ Real.exp (r * a) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hra : 0 ≤ (r:ℝ) * a := by positivity
    by_cases hD0 : D ≤ 0
    · nlinarith
    · have hD0' : 0 < D := lt_of_not_ge hD0
      nlinarith
  have hE : Real.exp (-(r * s^2 / n)) = Real.exp (-(4 * r * a)) := by
    congr 1; rw [ha]; field_simp
  rw [hE]
  calc (R.choose r : ℝ) * ((2:ℝ) ^ D * Real.exp (-(4 * r * a)))
      ≤ Real.exp (r * (Real.log 2 + a) + r) * (Real.exp (r * a) * Real.exp (-(4 * r * a))) := by
        apply mul_le_mul hchoose _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2D (by positivity)
    _ = Real.exp (r * (Real.log 2 + 1 - 2 * a)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-a) := by
        apply Real.exp_le_exp.mpr
        have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        have hb : Real.log 2 + 1 - a ≤ 0 := by linarith
        have h7 : (r:ℝ) * (Real.log 2 + 1 - a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hb
        have h8 : a ≤ (r:ℝ) * a := by nlinarith
        nlinarith

end L25

open L25

theorem solution {n d : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hd0 : 1 ≤ d) (hdn : d ≤ n) (C : Finset (Word n Alphabet))
    (hC : PairwiseAgreement C d) (A : Finset (Address n Alphabet)) (X : PMF (A → Bool))
    (D s : ℝ) (hX : (A.card : ℝ) - D ≤ minEntropy (weights X))
    (hs : 3 * Real.sqrt (n : ℝ) ≤ s) (hD : D ≤ s^2 / (8 * (d : ℝ))) :
    ((C.filter (fun c => 2 * surplusEta n s ≤ highValueProbability A X c s)).card : ℝ) <
        (n : ℝ) / ((d : ℝ) * surplusEta n s) ∧
      (∑ c ∈ C, max (highValueProbability A X c s - 2 * surplusEta n s) 0) ≤
        (n : ℝ) / ((d : ℝ) * surplusEta n s) := by
  have hn : 1 ≤ n := le_trans hd0 hdn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hs0 : 0 < s := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    linarith
  have hs2 : 9 * (n:ℝ) ≤ s^2 := by
    have h3 : (3 * Real.sqrt n)^2 = 9 * n := by rw [mul_pow, Real.sq_sqrt hnR.le]; norm_num
    have h4 : (3 * Real.sqrt n)^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) hs 2
    linarith
  have hηdef : surplusEta n s = Real.exp (-(s^2 / (4 * (n:ℝ)))) := rfl
  set η := surplusEta n s with hη
  have hη0 : 0 < η := by rw [hηdef]; exact Real.exp_pos _
  have hη1 : η < 1 := by
    rw [hηdef]
    have : 0 < s^2 / (4 * (n:ℝ)) := by positivity
    have h := Real.exp_lt_exp.mpr (show -(s^2 / (4 * (n:ℝ))) < 0 by linarith)
    rwa [Real.exp_zero] at h
  set r := n / d with hr
  have hr1 : 1 ≤ r := Nat.div_pos hdn (by omega)
  have hrd : r * d ≤ n := Nat.div_mul_le_self n d
  have hn2rd : n ≤ 2 * r * d := by
    have := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
    nlinarith
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr1
  set P : Word n Alphabet → ℝ := fun c => highValueProbability A X c s with hP
  set G := C.filter (fun c => 2 * η ≤ P c) with hG
  have hcount : (G.card : ℝ) < n / (d * η) := by
    by_contra hcon
    have hcon' : (n:ℝ) / (d * η) ≤ G.card := le_of_not_gt hcon
    have hrη : (r:ℝ) / η ≤ n / (d * η) := by
      rw [div_le_div_iff₀ hη0 (by positivity)]
      have : (r:ℝ) * d ≤ n := by exact_mod_cast hrd
      nlinarith
    have hRle : ⌈(r:ℝ)/η⌉₊ ≤ G.card := Nat.ceil_le.mpr (le_trans hrη hcon')
    set R := ⌈(r:ℝ)/η⌉₊ with hR
    obtain ⟨G', hG'G, hG'card⟩ := Finset.exists_subset_card_eq hRle
    have hR1 : (r:ℝ)/η ≤ R := Nat.le_ceil _
    have hR2 : (R:ℝ) < (r:ℝ)/η + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrη1 : (1:ℝ) ≤ r/η := by rw [le_div_iff₀ hη0]; linarith
    have hR2' : (R:ℝ) ≤ 2 * r / η := by
      have : (r:ℝ)/η + 1 ≤ 2 * r / η := by rw [mul_div_assoc]; linarith
      linarith
    have hRpos : (0:ℝ) < R := lt_of_lt_of_le (by positivity) hR1
    set N : (A → Bool) → ℕ := fun x => (G'.filter (fun c => HighValue A c s x)).card with hN
    -- expectation lower bound
    have hE : 2 * η * R ≤ ∑ x, weights X x * (N x : ℝ) := by
      calc 2 * η * R = ∑ c ∈ G', 2 * η := by
            rw [Finset.sum_const, hG'card, nsmul_eq_mul]; ring
        _ ≤ ∑ c ∈ G', P c :=
            Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp (hG'G hc)).2)
        _ = ∑ x, weights X x * (N x : ℝ) := by
            simp only [hP, highValueProbability, eventMass]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp only [hN]
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            split_ifs <;> simp
    -- expectation upper bound
    have hU : ∑ x, weights X x * (N x : ℝ) ≤
        ((r:ℝ) - 1) + R * eventMass (weights X) (fun x => r ≤ N x) := by
      unfold eventMass
      rw [Finset.mul_sum]
      have : (r:ℝ) - 1 = ∑ x, weights X x * ((r:ℝ) - 1) := by
        rw [← Finset.sum_mul, weights_sum]; ring
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have hNR : N x ≤ R := by
        rw [← hG'card]; exact Finset.card_filter_le _ _
      have hw := weights_nonneg X x
      split_ifs with h
      · have h1 : (N x : ℝ) ≤ R := by exact_mod_cast hNR
        nlinarith
      · have h2 : N x + 1 ≤ r := Nat.lt_of_not_le h
        have h3 : ((N x + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast h2
        push_cast at h3
        nlinarith
    have hgt : η < eventMass (weights X) (fun x => r ≤ N x) := by
      have h1 : (r:ℝ) ≤ η * R := by rw [div_le_iff₀ hη0] at hR1; linarith
      by_contra hle
      have hle' : eventMass (weights X) (fun x => r ≤ N x) ≤ η := le_of_not_gt hle
      have : R * eventMass (weights X) (fun x => r ≤ N x) ≤ R * η :=
        mul_le_mul_of_nonneg_left hle' hRpos.le
      nlinarith
    -- union bound
    have hub : eventMass (weights X) (fun x => r ≤ N x) ≤
        ∑ S ∈ G'.powersetCard r, eventMass (weights X) (fun x => ∀ c ∈ S, HighValue A c s x) := by
      unfold eventMass
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun x _ => ?_)
      split_ifs with h
      · obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq h
        have hSmem : S ∈ G'.powersetCard r :=
          Finset.mem_powersetCard.mpr ⟨hS.trans (Finset.filter_subset _ _), hScard⟩
        have hSall : ∀ c ∈ S, HighValue A c s x := fun c hc => (Finset.mem_filter.mp (hS hc)).2
        refine le_trans ?_ (Finset.single_le_sum (fun S' _ => ?_) hSmem)
        · split_ifs with h'
          · exact le_refl _
          · exact absurd hSall h'
        · split_ifs <;> simp [weights_nonneg]
      · exact Finset.sum_nonneg (fun S' _ => by split_ifs <;> simp [weights_nonneg])
    have hub2 : ∑ S ∈ G'.powersetCard r,
        eventMass (weights X) (fun x => ∀ c ∈ S, HighValue A c s x) ≤
          (R.choose r : ℝ) * ((2:ℝ)^D * Real.exp (-(r * s^2 / n))) := by
      calc ∑ S ∈ G'.powersetCard r, eventMass (weights X) (fun x => ∀ c ∈ S, HighValue A c s x)
          ≤ ∑ S ∈ G'.powersetCard r, (2:ℝ)^D * Real.exp (-(r * s^2 / n)) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hS' := Finset.mem_powersetCard.mp hS
            have hSC : S ⊆ C := hS'.1.trans (hG'G.trans (Finset.filter_subset _ _))
            have := inter_bound A X C S d hC hSC (by rw [hS'.2]; exact hr1)
              (by rw [hS'.2]; exact hrd) hn D s hs0 hX
            rw [hS'.2] at this
            exact this
        _ = (R.choose r : ℝ) * ((2:ℝ)^D * Real.exp (-(r * s^2 / n))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, hG'card, nsmul_eq_mul]
    have hnum := numeric_bound n d r R D s hn hd0 hr1 hn2rd hs2 hD (by rw [← hηdef]; exact hR2')
    rw [← hηdef] at hnum
    linarith
  refine ⟨hcount, ?_⟩
  calc ∑ c ∈ C, max (P c - 2 * η) 0 ≤ ∑ c ∈ C, (if 2 * η ≤ P c then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        have hP1 : P c ≤ 1 := eventMass_le_one X _
        split_ifs with h
        · exact max_le (by linarith) (by norm_num)
        · have : P c - 2 * η < 0 := by linarith [lt_of_not_ge h]
          rw [max_eq_right this.le]
    _ = G.card := by rw [Finset.sum_boole]
    _ ≤ n / (d * η) := hcount.le
