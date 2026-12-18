-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.Supplement.opi_classical_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:30:56.788592+00:00
-- url     : https://prove2.me/submissions/db875875-0489-4d1a-a644-332fe3df930b

import Definitions.hex_ff.hex_a8.Def_RandomStreamCI_CodeIntersection_Supplement_Asymptotics
import Theorems.hex_0b.hex_50.Thm_RandomStreamCI_CodeIntersection_Supplement_generalized_potential_bounds_success
import Theorems.hex_97.hex_54.Thm_RandomStreamCI_CodeIntersection_Supplement_generalized_convexity_bound
import Theorems.hex_9d.hex_e8.Thm_RandomStreamCI_CodeIntersection_Supplement_generalized_potential_growth

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement
open Filter Topology
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace T27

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

/-- Binomial point probabilities above the mean are exponentially small. -/
lemma choose_tail (m r : ℕ) (δ : ℝ) (hm : 0 < m) (hδ : 0 < δ) (hr : (m : ℝ) / 2 + δ ≤ r) :
    (m.choose r : ℝ) / 2 ^ m ≤ Real.exp (-(2 * δ^2 / m)) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hH := hoeffding_count (fun _ : Fin m => (1:ℝ)) δ m hδ hmR (by simp)
  rw [Fintype.card_fin] at hH
  have hinj : ((Finset.univ : Finset (Fin m)).powersetCard r).card ≤
      (Finset.univ.filter (fun x : Fin m → Bool =>
        δ ≤ ∑ u, (fun _ : Fin m => (1:ℝ)) u * ((if x u then (1:ℝ) else 0) - 1/2))).card := by
    apply Finset.card_le_card_of_injOn (fun S : Finset (Fin m) => fun i => decide (i ∈ S))
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : ∑ u : Fin m, (1:ℝ) * ((if decide (u ∈ S) = true then (1:ℝ) else 0) - 1/2)
          = (S.card : ℝ) - m / 2 := by
        simp only [one_mul, decide_eq_true_eq]
        rw [Finset.sum_sub_distrib, Finset.sum_boole]
        simp; ring
      rw [h1, hS.2]
      linarith
    · intro S _ S' _ h
      ext i
      have := congrFun h i
      simpa using this
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hinj
  have h2 : (m.choose r : ℝ) ≤ 2 ^ m * Real.exp (-(2 * δ^2 / m)) :=
    le_trans (by exact_mod_cast hinj) hH
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma beta_nonneg (m : ℕ) (r : ℤ) : 0 ≤ beta m r := by
  unfold beta
  split_ifs <;> positivity

lemma beta_le (m : ℕ) (r : ℤ) (δ : ℝ) (hδ : 0 < δ) (hm : 0 < m)
    (hr : (m : ℝ) / 2 + δ ≤ (r : ℝ)) : beta m r ≤ Real.exp (-(2 * δ^2 / m)) := by
  unfold beta
  split_ifs with h
  · have hr0 : 0 ≤ r := h.1
    have hrr : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
      have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
      exact_mod_cast this
    apply choose_tail m r.toNat δ hm hδ
    rw [hrr]; exact hr
  · exact (Real.exp_pos _).le

lemma beta_zero_of_gt (m : ℕ) (r : ℤ) (hr : (m : ℤ) < r) : beta m r = 0 := by
  unfold beta
  rw [if_neg (fun h => by omega)]

/-- The growth maximum of Lemma 26 at the parameters of Theorem 27. -/
lemma growth_bound (n τ : ℕ) (s Δ : ℝ) (hn : 1 ≤ n) (hΔ : 6 ≤ Δ)
    (hτ : (τ : ℝ) = n / 2 + Δ) (hs : s = Δ / 2) :
    growthMaximum n τ (surplusThreshold s) ≤ (n / 2) * Real.exp (-(Δ^2 / (8 * n))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  unfold growthMaximum
  apply csSup_le
  · refine ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩)⟩
  intro y hy
  rw [Finset.mem_coe, Finset.mem_image] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  rw [Finset.mem_range] at hk
  have hkR : (k : ℝ) < n := by exact_mod_cast hk
  have hb0 := beta_nonneg (n - k - 1) ((τ : ℤ) - (surplusThreshold s k : ℤ))
  have hfac0 : 0 ≤ ((n : ℝ) - k) / 2 := by linarith
  have hfac1 : ((n : ℝ) - k) / 2 ≤ n / 2 := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  -- the threshold is below k/2 + s + 2
  have hκ : (surplusThreshold s k : ℝ) < k / 2 + s + 2 := by
    unfold surplusThreshold
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (k : ℝ) / 2 + s by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [hs]; linarith)
    push_cast
    linarith
  set m := n - k - 1 with hm
  have hmR : (m : ℝ) = n - k - 1 := by
    rw [hm]
    have : k + 1 ≤ n := hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  set r : ℤ := (τ : ℤ) - (surplusThreshold s k : ℤ) with hr
  have hrR : (r : ℝ) = τ - surplusThreshold s k := by rw [hr]; push_cast; ring
  have hgap : (m : ℝ) / 2 + Δ / 4 ≤ (r : ℝ) := by
    rw [hmR, hrR, hτ]
    linarith [hs]
  have hexp_le : Real.exp (-(2 * (Δ / 4)^2 / m)) ≤ Real.exp (-(Δ^2 / (8 * n))) ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · right; exact h0
    · left
      apply Real.exp_le_exp.mpr
      have hmpos : (0:ℝ) < m := by exact_mod_cast hpos
      have hmn : (m : ℝ) ≤ n := by rw [hmR]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
      have : 2 * (Δ / 4)^2 / m = Δ^2 / (8 * m) := by field_simp; ring
      rw [this, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · -- m = 0: the binomial argument exceeds the range
    have hz : beta m r = 0 := by
      apply beta_zero_of_gt
      have : (0:ℝ) < r := by
        have : (0:ℝ) < Δ / 4 := by linarith
        have h' : (m : ℝ) = 0 := by exact_mod_cast h0
        linarith
      have : (0:ℤ) < r := by exact_mod_cast this
      rw [h0]; exact_mod_cast this
    rw [hz, mul_zero]
    positivity
  · have hbl := beta_le m r (Δ / 4) (by linarith) hpos hgap
    rcases hexp_le with hle | hm0
    · exact mul_le_mul hfac1 (le_trans hbl hle) hb0 (by positivity)
    · omega

section rs
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma mem_rsCode (α : Fin n ↪ F) (d : ℕ) (hd : d ≤ n) (c : Word n F) :
    c ∈ rsCode α d hd ↔ ∃ x : Fin d → F, ∀ i, c i = ∑ j : Fin d, α i ^ (j : ℕ) * x j := by
  unfold rsCode QAlgorithms.ReedSolomon.grsCode
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i => ?_⟩
    rw [← hx]
    simp [Matrix.mulVec, dotProduct, QAlgorithms.OPI.vandermondeEncoder, Matrix.diagonal_one]
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun i => ?_⟩
    rw [hx i]
    simp [Matrix.mulVec, dotProduct, QAlgorithms.OPI.vandermondeEncoder, Matrix.diagonal_one]

lemma rsCode_agreement (α : Fin n ↪ F) (d : ℕ) (hd : d ≤ n) (hd1 : 1 ≤ d) :
    PairwiseAgreement (rsCode α d hd) d := by
  intro c hc c' hc' hne
  obtain ⟨x, hx⟩ := (mem_rsCode α d hd c).mp hc
  obtain ⟨x', hx'⟩ := (mem_rsCode α d hd c').mp hc'
  set P : Polynomial F := ∑ j : Fin d, Polynomial.monomial (j : ℕ) (x j - x' j) with hP
  have heval : ∀ i, P.eval (α i) = c i - c' i := by
    intro i
    rw [hP, Polynomial.eval_finset_sum, hx i, hx' i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.eval_monomial]; ring
  have hP0 : P ≠ 0 := by
    intro h0
    apply hne
    funext i
    have := heval i
    rw [h0, Polynomial.eval_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hdeg : P.natDegree ≤ d - 1 := by
    rw [hP]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
  set Z := Finset.univ.filter (fun i => c i = c' i) with hZ
  have hsub : (Z.image α).val ⊆ P.roots := by
    intro y hy
    have hy' : y ∈ Z.image α := hy
    rw [Finset.mem_image] at hy'
    obtain ⟨i, hi, rfl⟩ := hy'
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, heval i]
    rw [hZ, Finset.mem_filter] at hi
    rw [hi.2, sub_self]
  have h1 := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ α.injective] at h1
  exact le_trans h1 hdeg

lemma rsCode_card_le (α : Fin n ↪ F) (d : ℕ) (hd : d ≤ n) :
    (rsCode α d hd).card ≤ (Fintype.card F) ^ d := by
  have hsub : rsCode α d hd ⊆ (Finset.univ : Finset (Fin d → F)).image
      (fun x => fun i => ∑ j : Fin d, α i ^ (j : ℕ) * x j) := by
    intro c hc
    obtain ⟨x, hx⟩ := (mem_rsCode α d hd c).mp hc
    rw [Finset.mem_image]
    exact ⟨x, Finset.mem_univ _, funext fun i => (hx i).symm⟩
  calc (rsCode α d hd).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → F)).card := Finset.card_image_le
    _ = (Fintype.card F) ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

lemma log_rsCode_le (α : Fin n ↪ F) (d : ℕ) (hd : d ≤ n) (hF : Fintype.card F = n + 1) :
    log₂ ((rsCode α d hd).card : ℝ) ≤ d * log₂ ((n : ℝ) + 1) := by
  have hcard := rsCode_card_le α d hd
  rw [hF] at hcard
  have hn1 : (1:ℝ) ≤ (n : ℝ) + 1 := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hR : 0 ≤ (d : ℝ) * log₂ ((n : ℝ) + 1) :=
    mul_nonneg (Nat.cast_nonneg d) (Real.logb_nonneg (by norm_num) hn1)
  rcases Nat.eq_zero_or_pos (rsCode α d hd).card with h0 | hpos
  · rw [h0]; simp [log₂]; exact hR
  · unfold log₂
    calc Real.logb 2 ((rsCode α d hd).card : ℝ) ≤ Real.logb 2 (((n : ℝ) + 1) ^ d) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos)
          exact_mod_cast hcard
      _ = d * Real.logb 2 ((n : ℝ) + 1) := by rw [Real.logb_pow]

end rs

lemma kappa_pos (s : ℝ) (k : ℕ) : 1 ≤ surplusThreshold s k := by
  unfold surplusThreshold; omega

lemma kappa_step (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    surplusThreshold s (k + 1) = surplusThreshold s k ∨
      surplusThreshold s (k + 1) = surplusThreshold s k + 1 := by
  unfold surplusThreshold
  have h1 : ⌈(k : ℝ) / 2 + s⌉₊ ≤ ⌈((k + 1 : ℕ) : ℝ) / 2 + s⌉₊ := by
    apply Nat.ceil_mono
    push_cast
    linarith
  have h2 : ⌈((k + 1 : ℕ) : ℝ) / 2 + s⌉₊ ≤ ⌈(k : ℝ) / 2 + s⌉₊ + 1 := by
    rw [Nat.ceil_le]
    have := Nat.le_ceil ((k : ℝ) / 2 + s)
    push_cast
    linarith
  omega

lemma growth_nonneg' (n τ : ℕ) (κ : ℕ → ℕ) (hn : 1 ≤ n) : 0 ≤ growthMaximum n τ κ := by
  unfold growthMaximum
  have hmem : ((n : ℝ) - (0:ℕ)) / 2 * beta (n - 0 - 1) ((τ : ℤ) - (κ 0 : ℤ)) ∈
      (↑((Finset.range n).image (fun k => ((n : ℝ) - k) / 2 *
        beta (n - k - 1) ((τ : ℤ) - (κ k : ℤ)))) : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩)
  have h0 : 0 ≤ ((n : ℝ) - (0:ℕ)) / 2 * beta (n - 0 - 1) ((τ : ℤ) - (κ 0 : ℤ)) := by
    apply mul_nonneg _ (beta_nonneg _ _)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp; positivity
  exact le_trans h0 (le_csSup (Set.Finite.bddAbove (Finset.finite_toSet _)) hmem)

/-- One deterministic program: Lemmas 23, 24 and 26 telescoped over the stream. -/
lemma program_bound {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    (n d w : ℕ) (C : Finset (Word n Alphabet)) (hd0 : 1 ≤ d) (hdn : d ≤ n)
    (hC : PairwiseAgreement C d) (τ : ℕ) (hτ0 : 1 ≤ τ) (hτn : τ ≤ n) (s Δ : ℝ)
    (hτΔ : (τ : ℝ) = n / 2 + Δ) (hs : s = Δ / 2) (hΔ8 : 8 ≤ Δ)
    (hs3 : 3 * Real.sqrt (n : ℝ) ≤ s)
    (hS : log₂ (w : ℝ) ≤ s^2 / (8 * (d : ℝ)) - log₂ (C.card : ℝ))
    (B : BranchingProgram n Alphabet w) :
    tauSuccess B C τ ≤ 2 * surplusEta n s + (Fintype.card (Address n Alphabet) : ℝ) *
      (((n : ℝ) / ((d : ℝ) * surplusEta n s) + 1) * ((n / 2) * Real.exp (-(Δ^2 / (8 * n))))) := by
  have hn1 : 1 ≤ n := le_trans hd0 hdn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn1
  have hs0 : 0 ≤ s := le_trans (by positivity) hs3
  set η := surplusEta n s with hηdef
  have hη0 : 0 < η := Real.exp_pos _
  have hη2 : η < 1 / 2 := by
    have hs2 : 9 * (n:ℝ) ≤ s^2 := by
      have h3 : (3 * Real.sqrt n)^2 = 9 * n := by rw [mul_pow, Real.sq_sqrt hnR.le]; norm_num
      have h4 : (3 * Real.sqrt n)^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) hs3 2
      linarith
    have ha : 9 / 4 ≤ s^2 / (4 * (n:ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hlt : η ≤ Real.exp (-(9/4)) := by
      rw [hηdef]; unfold surplusEta
      exact Real.exp_le_exp.mpr (by linarith)
    have he : Real.exp (-(9/4 : ℝ)) < 1 / 2 := by
      rw [Real.exp_neg]
      have : (2:ℝ) < Real.exp (9/4) := by
        have := Real.add_one_le_exp (9/4 : ℝ); linarith
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    linarith
  set κ := surplusThreshold s with hκdef
  have hκn : κ n ≤ τ := by
    have h1 : (κ n : ℝ) < n / 2 + s + 2 := by
      rw [hκdef]; unfold surplusThreshold
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (n : ℝ) / 2 + s by positivity)
      push_cast; linarith
    have h2 : (κ n : ℝ) < τ := by rw [hτΔ]; linarith
    exact_mod_cast h2.le
  have hadm : AdmissibleThreshold n τ κ :=
    ⟨fun k _ => kappa_pos s k, hκn, fun k _ => kappa_step s hs0 k⟩
  have h23 := generalized_potential_bounds_success B C η κ τ hη0 hη2 hτ0 hτn hadm
  set G := growthMaximum n τ κ with hGdef
  have hG0 : 0 ≤ G := growth_nonneg' n τ κ hn1
  set Bd : ℝ := ((n : ℝ) / ((d : ℝ) * η) + 1) * G with hBd
  have hstep : ∀ t : ℕ, t ≤ Fintype.card (Address n Alphabet) →
      vertexPotential B C η κ τ t ≤ t * Bd := by
    intro t
    induction t with
    | zero => intro _; rw [h23.1]; simp
    | succ t ih =>
      intro ht
      have ht' : t < Fintype.card (Address n Alphabet) := ht
      have hih := ih ht'.le
      set tt : Fin (Fintype.card (Address n Alphabet)) := ⟨t, ht'⟩
      have h24 := generalized_convexity_bound B C η κ τ hη0 hη2 hτ0 hτn
        (fun k _ => kappa_pos s k) tt
      have h26 := generalized_potential_growth hd0 hdn C hC s (le_trans (le_refl _) hs3)
        (by rw [← hηdef]; exact hη2) B τ hτ0 hτn hS tt
      rw [← hηdef, ← hκdef] at h26
      have hK1 : (1:ℝ) ≤ (Fintype.card (Address n Alphabet) : ℝ) - (tt.val : ℝ) := by
        have : ((t + 1 : ℕ) : ℝ) ≤ Fintype.card (Address n Alphabet) := by exact_mod_cast ht
        push_cast at this
        show (1:ℝ) ≤ (Fintype.card (Address n Alphabet) : ℝ) - (t : ℝ)
        linarith
      have hcoef : 0 ≤ (n : ℝ) / ((d : ℝ) * η) + 1 := by positivity
      have hdiv : ((n : ℝ) / ((d : ℝ) * η) + 1) /
          ((Fintype.card (Address n Alphabet) : ℝ) - tt.val) * G ≤ Bd := by
        rw [hBd]
        apply mul_le_mul_of_nonneg_right _ hG0
        exact div_le_self hcoef hK1
      have : vertexPotential B C η κ τ (t + 1) ≤ vertexPotential B C η κ τ t + Bd := by
        have e : (tt.val + 1) = t + 1 := rfl
        have e2 : tt.val = t := rfl
        rw [e2] at h26
        linarith
      push_cast
      linarith
  have hM := hstep (Fintype.card (Address n Alphabet)) le_rfl
  have hGb : G ≤ (n / 2) * Real.exp (-(Δ^2 / (8 * n))) :=
    growth_bound n τ s Δ hn1 (by linarith) hτΔ hs
  have hcoef : 0 ≤ (n : ℝ) / ((d : ℝ) * η) + 1 := by positivity
  calc tauSuccess B C τ ≤ 2 * η + vertexPotential B C η κ τ (Fintype.card (Address n Alphabet)) :=
        h23.2
    _ ≤ 2 * η + (Fintype.card (Address n Alphabet) : ℝ) * Bd := by linarith
    _ ≤ 2 * η + (Fintype.card (Address n Alphabet) : ℝ) *
          (((n : ℝ) / ((d : ℝ) * η) + 1) * ((n / 2) * Real.exp (-(Δ^2 / (8 * n))))) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hGb hcoef

/-- The final numerical estimate (110)–(112). -/
lemma final_numeric (n d : ℕ) (Δ : ℝ) (hn2 : 2 ≤ n) (hd0 : 1 ≤ d) (hdn : d ≤ n)
    (hΔ2 : (d : ℝ) * n / 64 ≤ Δ^2) (hdlog : 16384 * log₂ (n : ℝ) ≤ d) :
    2 * Real.exp (-((Δ / 2)^2 / (4 * (n : ℝ)))) + ((n : ℝ) * ((n : ℝ) + 1)) *
      (((n : ℝ) / ((d : ℝ) * Real.exp (-((Δ / 2)^2 / (4 * (n : ℝ))))) + 1) *
        ((n / 2) * Real.exp (-(Δ^2 / (8 * n))))) ≤ Real.exp (-((d : ℝ) / 2048)) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hdnR : (d:ℝ) ≤ n := by exact_mod_cast hdn
  set η := Real.exp (-((Δ / 2)^2 / (4 * (n : ℝ)))) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hηe : η = Real.exp (-(Δ^2 / (16 * n))) := by
    rw [hη]; congr 1; field_simp; ring
  have hη1 : η ≤ 1 := by
    rw [hηe]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ Δ^2 / (16 * n) := by positivity
    linarith
  have hsq : Real.exp (-(Δ^2 / (8 * n))) = η^2 := by
    rw [hηe, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  have hge1 : 1 ≤ (n : ℝ) / ((d : ℝ) * η) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcoef : (n : ℝ) / ((d : ℝ) * η) + 1 ≤ 2 * ((n : ℝ) / ((d : ℝ) * η)) := by linarith
  have hmain : ((n : ℝ) * ((n : ℝ) + 1)) *
      (((n : ℝ) / ((d : ℝ) * η) + 1) * ((n / 2) * Real.exp (-(Δ^2 / (8 * n))))) ≤
      2 * (n : ℝ)^4 * η := by
    rw [hsq]
    have h1 : ((n : ℝ) / ((d : ℝ) * η) + 1) * ((n / 2) * η^2) ≤
        2 * ((n : ℝ) / ((d : ℝ) * η)) * ((n / 2) * η^2) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have h2 : 2 * ((n : ℝ) / ((d : ℝ) * η)) * ((n / 2) * η^2) = (n : ℝ)^2 * η / d := by
      field_simp
    have h3 : (n : ℝ)^2 * η / d ≤ (n : ℝ)^2 * η := div_le_self (by positivity) hdR
    have h4 : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ)^2 := by nlinarith
    calc ((n : ℝ) * ((n : ℝ) + 1)) * (((n : ℝ) / ((d : ℝ) * η) + 1) * ((n / 2) * η^2))
        ≤ ((n : ℝ) * ((n : ℝ) + 1)) * ((n : ℝ)^2 * η) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ (2 * (n : ℝ)^2) * ((n : ℝ)^2 * η) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 * (n : ℝ)^4 * η := by ring
  have hηd : η ≤ Real.exp (-((d : ℝ) / 1024)) := by
    rw [hηe]; apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  -- 4 n^4 ≤ exp(d/2048)
  have hlogn : Real.log n ≤ (d : ℝ) / 16384 := by
    have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog₂ : log₂ (n : ℝ) = Real.log n / Real.log 2 := rfl
    have hlnn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have : Real.log n ≤ log₂ (n : ℝ) := by
      rw [hlog₂, le_div_iff₀ hl2p]; nlinarith
    linarith
  have hlog4 : Real.log 4 ≤ 4 * Real.log n := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
    have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hpoly : 4 * (n : ℝ)^4 ≤ Real.exp ((d : ℝ) / 2048) := by
    have hpos : 0 < 4 * (n : ℝ)^4 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  calc 2 * η + ((n : ℝ) * ((n : ℝ) + 1)) *
        (((n : ℝ) / ((d : ℝ) * η) + 1) * ((n / 2) * Real.exp (-(Δ^2 / (8 * n)))))
      ≤ 2 * η + 2 * (n : ℝ)^4 * η := by linarith
    _ ≤ 4 * (n : ℝ)^4 * η := by
        have : (1:ℝ) ≤ (n : ℝ)^4 := one_le_pow₀ (by linarith)
        nlinarith
    _ ≤ 4 * (n : ℝ)^4 * Real.exp (-((d : ℝ) / 1024)) :=
        mul_le_mul_of_nonneg_left hηd (by positivity)
    _ ≤ Real.exp ((d : ℝ) / 2048) * Real.exp (-((d : ℝ) / 1024)) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = Real.exp (-((d : ℝ) / 2048)) := by rw [← Real.exp_add]; congr 1; ring

lemma weights_sum {α : Type*} [Fintype α] (p : PMF α) : ∑ x, weights p x = 1 := by
  unfold weights
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x)]
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [h]; simp

lemma eventually_bound {f : ℕ → ℝ} (hf : Tendsto f opiAtTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → AdmissibleLength n → f n < ε := by
  have h1 : ∀ᶠ n in opiAtTop, f n < ε := hf.eventually (gt_mem_nhds hε)
  unfold opiAtTop at h1
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  exact ⟨N, fun n hn ha => hN n hn ha⟩

end T27

open T27

theorem solution (d : ℕ → ℕ) (hd : DegreeFamily d)
    (hlarge : Tendsto (fun n : ℕ => log₂ (n : ℝ) / (d n : ℝ)) opiAtTop (𝓝 0))
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ) * log₂ (n : ℝ) / (n : ℝ))
      opiAtTop (𝓝 0)) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ hn : AdmissibleLength n,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
      Fintype.card F = n + 1 → ∀ α : Fin n ↪ F, (∀ i, α i ≠ 0) →
      ∀ S : ℕ, (S : ℝ) ≤ c * n →
      ∀ (Ω : Type) [Fintype Ω] (p : PMF Ω) (B : Ω → BranchingProgram n F (2^S)),
        randomizedTauSuccess p B (rsCode α (d n) (hd n hn).2)
          (target n (d n)) ≤ (2 : ℝ) ^ (-a * (d n : ℝ)) := by
  obtain ⟨N1, hN1⟩ := eventually_bound hlarge (1 / 16384) (by norm_num)
  obtain ⟨N2, hN2⟩ := eventually_bound hsmall (1 / 8192) (by norm_num)
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / 4096, 1 / (2048 * Real.log 2), by norm_num, by positivity,
    max (max N1 N2) 16, ?_⟩
  intro n hnN hn F _ _ _ _ hF α _ S hS Ω _ p B
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnN
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  obtain ⟨hd1, hdn⟩ := hd n hn
  set dn := d n with hdn_def
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0:ℝ) < n := by linarith
  have hdR : (1:ℝ) ≤ dn := by exact_mod_cast hd1
  have hdnR : (dn:ℝ) ≤ n := by exact_mod_cast hdn
  -- the two asymptotic conditions at n
  have hlog1 : (1:ℝ) ≤ log₂ (n : ℝ) := by
    unfold log₂
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0]
    norm_num; linarith
  have hA : 16384 * log₂ (n : ℝ) ≤ dn := by
    have := hN1 n hnN1 hn
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  have hB : (dn : ℝ) * log₂ (n : ℝ) ≤ n / 8192 := by
    have := hN2 n hnN2 hn
    rw [div_lt_iff₀ hn0] at this
    linarith
  have hd16 : (16384:ℝ) ≤ dn := by linarith
  -- the target and its surplus
  set τ := target n dn with hτdef
  set Δ : ℝ := (τ : ℝ) - n / 2 with hΔdef
  have hsqrt_nn : 0 ≤ Real.sqrt ((dn : ℝ) * n) := Real.sqrt_nonneg _
  have hτge : (n : ℝ) / 2 + Real.sqrt ((dn : ℝ) * n) / 8 ≤ τ := by
    rw [hτdef]; unfold target; exact Nat.le_ceil _
  have hτlt : (τ : ℝ) < (n : ℝ) / 2 + Real.sqrt ((dn : ℝ) * n) / 8 + 1 := by
    rw [hτdef]; unfold target
    exact Nat.ceil_lt_add_one (by positivity)
  have hΔge : Real.sqrt ((dn : ℝ) * n) / 8 ≤ Δ := by rw [hΔdef]; linarith
  have hsq_dn : Real.sqrt ((dn : ℝ) * n) ^ 2 = (dn : ℝ) * n := Real.sq_sqrt (by positivity)
  have hΔ2 : (dn : ℝ) * n / 64 ≤ Δ^2 := by
    have h0 : 0 ≤ Real.sqrt ((dn : ℝ) * n) / 8 := by positivity
    have := pow_le_pow_left₀ h0 hΔge 2
    rw [div_pow, hsq_dn] at this
    linarith
  have hsqrt_d : Real.sqrt ((dn : ℝ) * n) = Real.sqrt dn * Real.sqrt n :=
    Real.sqrt_mul (by positivity) _
  have hsd : (128:ℝ) ≤ Real.sqrt dn := by
    rw [show (128:ℝ) = Real.sqrt 16384 by
      rw [show (16384:ℝ) = 128^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd16
  have hsn1 : (1:ℝ) ≤ Real.sqrt n := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hΔ8 : (8:ℝ) ≤ Δ := by
    have : (128:ℝ) ≤ Real.sqrt ((dn : ℝ) * n) := by rw [hsqrt_d]; nlinarith
    linarith
  have hs3 : 3 * Real.sqrt (n : ℝ) ≤ Δ / 2 := by
    have : 128 * Real.sqrt n ≤ Real.sqrt ((dn : ℝ) * n) := by
      rw [hsqrt_d]; nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have hsnn := Real.sqrt_nonneg (n : ℝ)
    linarith
  have hsqrt_le : Real.sqrt ((dn : ℝ) * n) ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hτn : τ ≤ n := by
    have : (τ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hτ1 : 1 ≤ τ := by
    have : (0:ℝ) < τ := by linarith
    have : 0 < τ := by exact_mod_cast this
    omega
  have hτΔ : (τ : ℝ) = n / 2 + Δ := by rw [hΔdef]; ring
  set C := rsCode α dn hdn with hCdef
  have hCagr : PairwiseAgreement C dn := rsCode_agreement α dn hdn hd1
  -- the space budget
  have hlogC : log₂ (C.card : ℝ) ≤ n / 4096 := by
    have h1 := log_rsCode_le α dn hdn hF
    have h2 : log₂ ((n : ℝ) + 1) ≤ 2 * log₂ (n : ℝ) := by
      unfold log₂
      have h3 : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 (2 * n) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h3
      unfold log₂ at hlog1
      linarith
    have h4 : (dn : ℝ) * log₂ ((n : ℝ) + 1) ≤ (dn : ℝ) * (2 * log₂ (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hspace : log₂ ((2 ^ S : ℕ) : ℝ) ≤ (Δ / 2)^2 / (8 * (dn : ℝ)) - log₂ (C.card : ℝ) := by
    have h1 : log₂ ((2 ^ S : ℕ) : ℝ) = S := by
      unfold log₂; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have h2 : (n : ℝ) / 2048 ≤ (Δ / 2)^2 / (8 * (dn : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    rw [h1]
    have : (S : ℝ) ≤ n / 4096 := by linarith
    linarith
  -- each deterministic program
  have hM : (Fintype.card (Address n F) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, hF]; push_cast; ring
  have hprog : ∀ ω, tauSuccess (B ω) C τ ≤ Real.exp (-((dn : ℝ) / 2048)) := by
    intro ω
    have h := program_bound n dn (2 ^ S) C hd1 hdn hCagr τ hτ1 hτn (Δ / 2) Δ hτΔ rfl
      (by linarith) hs3 hspace (B ω)
    rw [hM] at h
    have hfin := final_numeric n dn Δ (by omega) hd1 hdn hΔ2 hA
    unfold surplusEta at h
    linarith
  -- averaging over the coins
  have hrand : randomizedTauSuccess p B C τ ≤ Real.exp (-((dn : ℝ) / 2048)) := by
    unfold randomizedTauSuccess
    calc ∑ ω, weights p ω * tauSuccess (B ω) C τ
        ≤ ∑ ω, weights p ω * Real.exp (-((dn : ℝ) / 2048)) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hprog ω) ENNReal.toReal_nonneg)
      _ = Real.exp (-((dn : ℝ) / 2048)) := by rw [← Finset.sum_mul, weights_sum, one_mul]
  have hfinal : (2 : ℝ) ^ (-(1 / (2048 * Real.log 2)) * (dn : ℝ)) =
      Real.exp (-((dn : ℝ) / 2048)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  rw [hfinal]
  exact hrand
