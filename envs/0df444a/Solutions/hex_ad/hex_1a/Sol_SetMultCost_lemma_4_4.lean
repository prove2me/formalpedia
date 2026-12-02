-- Prove2me | solution 1 for SetMultCost.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:06:52.394581+00:00
-- url     : https://prove2.me/submissions/2059b419-d729-44cf-868f-371125663929

import Mathlib
import Definitions.hex_82.hex_29.Def_SetMultCost_IsSetMultilinearOn
import Definitions.hex_03.hex_67.Def_SetMultCost_relrk
import Definitions.hex_df.hex_51.Def_SetMultCost_IsTauSProduct
import Definitions.hex_e2.hex_e8.Def_SetMultCost_IsMGood
import Theorems.hex_fa.hex_95.Thm_SetMultCost_lemma_2_2

section
namespace SetMultCost.Dev.L44
open MvPolynomial

section alg
variable {σ ι F : Type*} [CommSemiring F] [DecidableEq ι] (part : σ → ι)

def pdeg (i : ι) (m : σ →₀ ℕ) : ℕ := m.sum fun x e => if part x = i then e else 0

lemma pdeg_add (i : ι) (m1 m2 : σ →₀ ℕ) : pdeg part i (m1 + m2) = pdeg part i m1 + pdeg part i m2 := by
  unfold pdeg
  apply Finsupp.sum_add_index'
  · intro x; simp
  · intro x a b; split_ifs <;> simp

lemma setmult_mul [DecidableEq σ] {T1 T2 : Finset ι} {p q : MvPolynomial σ F}
    (h1 : IsSetMultilinearOn part T1 p) (h2 : IsSetMultilinearOn part T2 q)
    (hd : Disjoint T1 T2) : IsSetMultilinearOn part (T1 ∪ T2) (p * q) := by
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
  have e1 := h1 a ha i
  have e2 := h2 b hb i
  change pdeg part i (a + b) = _
  rw [pdeg_add]
  change pdeg part i a = _ at e1
  change pdeg part i b = _ at e2
  rw [e1, e2]
  by_cases hi1 : i ∈ T1
  · have : i ∉ T2 := Finset.disjoint_left.1 hd hi1
    simp [hi1, this]
  · by_cases hi2 : i ∈ T2 <;> simp [hi1, hi2]

lemma setmult_one [DecidableEq σ] [Nontrivial F] : IsSetMultilinearOn part (∅ : Finset ι) (1 : MvPolynomial σ F) := by
  intro m hm i
  rw [MvPolynomial.support_one] at hm
  have : m = 0 := by simpa using hm
  subst this
  simp

lemma setmult_prod [DecidableEq σ] [Nontrivial F] {κ : Type*} (s : Finset κ) (G : κ → MvPolynomial σ F)
    (Ts : κ → Finset ι) (h : ∀ j ∈ s, IsSetMultilinearOn part (Ts j) (G j))
    (hd : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → Disjoint (Ts j) (Ts j')) [DecidableEq κ] :
    IsSetMultilinearOn part (s.biUnion Ts) (∏ j ∈ s, G j) := by
  induction s using Finset.induction_on with
  | empty => simpa using setmult_one part
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    apply setmult_mul part (h a (Finset.mem_insert_self _ _))
    · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (fun j hj j' hj' => hd j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj'))
    · rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun e => ha (e ▸ hj))

lemma setmult_deg [Fintype ι] {T : Finset ι} {Q : MvPolynomial σ F}
    (h : IsSetMultilinearOn part T Q) {m : σ →₀ ℕ} (hm : m ∈ Q.support) :
    (m.sum fun _ e => e) = T.card := by
  have h1 : ∑ i, pdeg part i m = m.sum fun _ e => e := by
    unfold pdeg Finsupp.sum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp
  rw [← h1]
  have : ∀ i, pdeg part i m = if i ∈ T then 1 else 0 := fun i => h m hm i
  simp [this]

lemma setmult_totalDegree [Fintype ι] {T : Finset ι} {Q : MvPolynomial σ F}
    (h : IsSetMultilinearOn part T Q) (hQ : Q ≠ 0) : Q.totalDegree = T.card := by
  have hne : Q.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  unfold MvPolynomial.totalDegree
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    exact (setmult_deg part h hm).le
  · obtain ⟨m, hm⟩ := hne
    rw [← setmult_deg part h hm]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm

end alg

section rel
variable {F : Type*} [Field F] {d : ℕ}

lemma relrkAB_le_one (A B : ℕ) (P T : Finset (Fin d)) (Q : MvPolynomial (Var d (sizeFn P A B)) F) :
    relrkAB A B P T Q ≤ 1 := by
  unfold relrkAB
  apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have hR : Fintype.card ((i : ↥(T ∩ P)) → Fin (sizeFn P A B i.1)) = A ^ (T ∩ P).card := by
    rw [Fintype.card_pi]
    have : ∀ i : ↥(T ∩ P), Fintype.card (Fin (sizeFn P A B i.1)) = A := by
      intro i
      have : i.1 ∈ P := (Finset.mem_inter.1 i.2).2
      simp [sizeFn, this]
    simp [this]
  have hC : Fintype.card ((i : ↥(T \ P)) → Fin (sizeFn P A B i.1)) = B ^ (T \ P).card := by
    rw [Fintype.card_pi]
    have : ∀ i : ↥(T \ P), Fintype.card (Fin (sizeFn P A B i.1)) = B := by
      intro i
      have : i.1 ∉ P := (Finset.mem_sdiff.1 i.2).2
      simp [sizeFn, this]
    simp [this]
  have h1 := Matrix.rank_le_card_height (coeffMatrix P T Q)
  have h2 := Matrix.rank_le_card_width (coeffMatrix P T Q)
  rw [hR] at h1
  rw [hC] at h2
  have : (coeffMatrix P T Q).rank ^ 2 ≤ A ^ (T ∩ P).card * B ^ (T \ P).card := by
    rw [pow_two]; exact Nat.mul_le_mul h1 h2
  exact_mod_cast this

lemma relrkAB_zero (A B : ℕ) (P T : Finset (Fin d)) :
    relrkAB A B P T (0 : MvPolynomial (Var d (sizeFn P A B)) F) = 0 := by
  unfold relrkAB
  have : coeffMatrix P T (0 : MvPolynomial (Var d (sizeFn P A B)) F) = 0 := by
    ext i j; simp [coeffMatrix]
  simp [this]

lemma relrkAB_nonneg (A B : ℕ) (P T : Finset (Fin d)) (Q : MvPolynomial (Var d (sizeFn P A B)) F) :
    0 ≤ relrkAB A B P T Q := by
  unfold relrkAB; positivity

lemma key_pow {d : ℕ} (hd : 2 ≤ d) (x : ℝ) (hx : (d : ℝ) ≤ x) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ d) :
    1 / (1 - 1 / x) ^ (e / 2) ≤ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : 0 < x := by linarith
  have hy : 1 - 1 / (d : ℝ) ≤ 1 - 1 / x := by
    have : 1 / x ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le (by linarith) hx
    linarith
  have hd1 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  have hy0 : 0 < 1 - 1 / (d : ℝ) := by linarith
  have hy1 : 1 - 1 / x ≤ 1 := by have : 0 < 1 / x := by positivity
                                 linarith
  have hB : 1 / 2 ≤ (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
    have := one_add_mul_self_le_rpow_one_add (s := -(1 / (d : ℝ))) (by
      have : 1 / (d : ℝ) ≤ 1 := by linarith
      linarith) (p := (d : ℝ) / 2) (by linarith)
    have e1 : (d : ℝ) / 2 * -(1 / (d : ℝ)) = -(1 / 2) := by field_simp
    rw [e1] at this
    have e2 : (1 + -(1 / (d : ℝ))) = 1 - 1 / d := by ring
    rw [e2] at this
    linarith
  have h1 : (1 - 1 / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ (1 - 1 / (d : ℝ)) ^ (e / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hy0 (by linarith) (by linarith)
  have h2 : (1 - 1 / (d : ℝ)) ^ (e / 2) ≤ (1 - 1 / x) ^ (e / 2) :=
    Real.rpow_le_rpow hy0.le hy (by linarith)
  have h3 : 0 < (1 - 1 / (d : ℝ)) ^ (e / 2) := by positivity
  rw [div_le_iff₀ (by linarith)]
  linarith

end rel

section main
open Finset

set_option maxHeartbeats 1000000 in
theorem prod_bound (F : Type*) [Field F] {d n : ℕ} (hd : 2 ≤ d) (τ : ℕ → ℕ)
    (S : Finset ℕ) (m : ℝ) (hm : 0 ≤ m) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hn : (d : ℝ) ≤ (n : ℝ) ^ α) (hgood : IsMGood α m τ S) (P : Finset (Fin d))
    (G : List (MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F))
    (hSM : IsSetMultilinearProduct Sigma.fst Finset.univ G) (hT : IsTauSProduct τ S G) :
    relrk n α P Finset.univ G.prod ≤ 2 * (n : ℝ) ^ (-(m / 2)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    have := Real.rpow_le_one (Nat.cast_nonneg n) hcon hα.le
    linarith
  have hx1 : (1 : ℝ) < (n : ℝ) ^ α := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hrhs : 0 ≤ 2 * (n : ℝ) ^ (-(m / 2)) := by positivity
  obtain ⟨Ts, hTs, hdisj, hunion⟩ := hSM
  by_cases hz : ∃ j, G.get j = 0
  · obtain ⟨j, hj⟩ := hz
    have hmem : (0 : MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F) ∈ G := by
      rw [← hj]; exact List.get_mem _ _
    have : G.prod = 0 := List.prod_eq_zero hmem
    rw [this]
    unfold relrk
    rw [relrkAB_zero]
    exact hrhs
  push Not at hz
  set g := G.get with hg
  have hprod : G.prod = ∏ j, g j := by
    rw [← List.prod_ofFn, hg, List.ofFn_get]
  have hL := lemma_2_2 F α hα hα1 (by omega) hn P
  have hmult := hL.2.1 G.length g Ts hTs hdisj
  rw [hunion] at hmult
  rw [hprod, hmult]
  obtain ⟨i, hiS, hi1, V, hV1, hV2⟩ := hT
  have hcard : ∀ j, (g j).totalDegree = (Ts j).card := fun j =>
    setmult_totalDegree Sigma.fst (hTs j) (hz j)
  have hsplit : ∀ j, (Ts j ∩ P).card + (Ts j \ P).card = (Ts j).card := fun j =>
    Finset.card_inter_add_card_sdiff _ _
  let a : Fin G.length → ℕ := fun j => if j ∈ V then (Ts j ∩ P).card else 0
  let b : Fin G.length → ℕ := fun j => if j ∈ V then (Ts j \ P).card else 0
  have hab1 : ∀ j, a j + b j ≤ τ (i - 1) := by
    intro j
    by_cases hj : j ∈ V
    · simp only [a, b, hj, if_true]
      rw [hsplit j, ← hcard j]; exact hV2 j hj
    · simp [a, b, hj]
  have hab2 : τ i < ∑ j, (a j + b j) := by
    have h1 : ∑ j, (a j + b j) = ∑ j ∈ V, (Ts j).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ V)]
      have e1 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ V), (a j + b j) = ∑ j ∈ V, (Ts j).card := by
        have : Finset.univ.filter (fun j => j ∈ V) = V := by ext; simp
        rw [this]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [a, b, hj, if_true]
        exact hsplit j
      have e2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ V), (a j + b j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp at hj
        simp [a, b, hj]
      rw [e1, e2, add_zero]
    rw [h1]
    calc τ i < (∏ j ∈ V, g j).totalDegree := hV1
      _ ≤ ∑ j ∈ V, (g j).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ = ∑ j ∈ V, (Ts j).card := Finset.sum_congr rfl (fun j _ => hcard j)
  have hm' := hgood.2.2 i hiS hi1 G.length a b hab1 hab2
  -- the sum over V
  have hsumV : ∑ j, |(a j : ℝ) * α - (b j : ℝ)| = ∑ j ∈ V, |((Ts j ∩ P).card : ℝ) * α - ((Ts j \ P).card : ℝ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ V)]
    have : Finset.univ.filter (fun j => j ∈ V) = V := by ext; simp
    rw [this]
    have e2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ V), |(a j : ℝ) * α - (b j : ℝ)| = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp at hj
      simp [a, b, hj]
    rw [e2, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [a, b, hj]
  rw [hsumV] at hm'
  -- per-factor bounds
  set y : ℝ := 1 - 1 / (n : ℝ) ^ α with hy
  have hper : ∀ j ∈ V, relrk n α P (Ts j) (g j) ≤
      1 / (n : ℝ) ^ (|((Ts j ∩ P).card : ℝ) * α - ((Ts j \ P).card : ℝ)| / 2) *
        (1 / y ^ (((Ts j ∩ P).card : ℝ) / 2)) := by
    intro j _
    have := hL.2.2.2 hx1 (Ts j) (g j) (hTs j)
    have e : α * ((Ts j ∩ P).card : ℝ) = ((Ts j ∩ P).card : ℝ) * α := mul_comm _ _
    rw [e] at this
    exact this
  have hone : ∀ j, relrk n α P (Ts j) (g j) ≤ 1 := fun j => relrkAB_le_one _ _ _ _ _
  have hnn : ∀ j, 0 ≤ relrk n α P (Ts j) (g j) := fun j => relrkAB_nonneg _ _ _ _ _
  have hy0 : 0 < y := by
    have : 1 / (n : ℝ) ^ α < 1 := by
      rw [div_lt_one (by linarith)]; exact hx1
    rw [hy]; linarith
  have step1 : ∏ j, relrk n α P (Ts j) (g j) ≤ ∏ j ∈ V, relrk n α P (Ts j) (g j) := by
    have hc : ∏ j ∈ Vᶜ, relrk n α P (Ts j) (g j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => hnn j) (fun j _ => hone j)
    have h0 : 0 ≤ ∏ j ∈ V, relrk n α P (Ts j) (g j) := Finset.prod_nonneg (fun j _ => hnn j)
    have hfac := Finset.prod_mul_prod_compl V (fun j => relrk n α P (Ts j) (g j))
    rw [← hfac]
    nlinarith
  have step2 : ∏ j ∈ V, relrk n α P (Ts j) (g j) ≤
      ∏ j ∈ V, (1 / (n : ℝ) ^ (|((Ts j ∩ P).card : ℝ) * α - ((Ts j \ P).card : ℝ)| / 2) *
        (1 / y ^ (((Ts j ∩ P).card : ℝ) / 2))) :=
    Finset.prod_le_prod (fun j _ => hnn j) hper
  rw [Finset.prod_mul_distrib] at step2
  have hA : ∏ j ∈ V, 1 / (n : ℝ) ^ (|((Ts j ∩ P).card : ℝ) * α - ((Ts j \ P).card : ℝ)| / 2)
      ≤ (n : ℝ) ^ (-(m / 2)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Real.rpow_sum_of_pos hn0, ← Finset.sum_div,
      Real.rpow_neg hn0.le, one_div]
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  have hBsum : ∑ j ∈ V, (Ts j ∩ P).card ≤ d := by
    have hdj : (V : Set (Fin G.length)).PairwiseDisjoint (fun j => Ts j ∩ P) := by
      intro j _ j' _ hne
      exact (hdisj j j' hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdj]
    calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := by simp
  have hB : ∏ j ∈ V, (1 / y ^ (((Ts j ∩ P).card : ℝ) / 2)) ≤ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Real.rpow_sum_of_pos hy0, ← Finset.sum_div]
    have := key_pow hd ((n : ℝ) ^ α) hn (∑ j ∈ V, ((Ts j ∩ P).card : ℝ)) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by
      have : ((∑ j ∈ V, (Ts j ∩ P).card : ℕ) : ℝ) ≤ d := by exact_mod_cast hBsum
      rw [Nat.cast_sum] at this
      exact this)
    exact this
  calc _ ≤ _ := step1.trans step2
    _ ≤ (n : ℝ) ^ (-(m / 2)) * 2 := mul_le_mul hA hB (by
        apply Finset.prod_nonneg; intro j _; positivity) (by positivity)
    _ = _ := mul_comm _ _

end main

end SetMultCost.Dev.L44

namespace SetMultCost

theorem chk_lemma_4_4 (F : Type*) [Field F] {d n : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (τ : ℕ → ℕ)
    (hτ : MonotoneOn τ (Set.Iic ℓ)) (hτd : τ ℓ < d) (hτ0 : τ 0 = 1) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 ℓ) (m : ℝ) (hm : 0 ≤ m) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hn : (d : ℝ) ≤ (n : ℝ) ^ α) (hgood : IsMGood α m τ S) (P : Finset (Fin d)) :
    (∀ G : List (MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F),
      IsSetMultilinearProduct Sigma.fst Finset.univ G → IsTauSProduct τ S G →
      relrk n α P Finset.univ G.prod ≤ 2 * (n : ℝ) ^ (-(m / 2))) ∧
    (∀ (s : ℕ) (Gs : Fin s → List (MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F)),
      (∀ i, IsSetMultilinearProduct Sigma.fst Finset.univ (Gs i)) →
      (∀ i, IsTauSProduct τ S (Gs i)) →
      relrk n α P Finset.univ (∑ i, (Gs i).prod) ≤ 2 * (s : ℝ) * (n : ℝ) ^ (-(m / 2))) := by
  have h1 : ∀ G : List (MvPolynomial (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F),
      IsSetMultilinearProduct Sigma.fst Finset.univ G → IsTauSProduct τ S G →
      relrk n α P Finset.univ G.prod ≤ 2 * (n : ℝ) ^ (-(m / 2)) :=
    fun G h1 h2 => Dev.L44.prod_bound F hd τ S m hm α hα hα1 hn hgood P G h1 h2
  refine ⟨h1, ?_⟩
  intro s Gs hSM hT
  have hL := lemma_2_2 F α hα hα1 (by omega) hn P
  have hsm : ∀ i, IsSetMultilinearOn Sigma.fst Finset.univ (Gs i).prod := by
    intro i
    obtain ⟨Ts, hTs, hdisj, hunion⟩ := hSM i
    have hprod : (Gs i).prod = ∏ j, (Gs i).get j := by
      rw [← List.prod_ofFn, List.ofFn_get]
    rw [hprod, ← hunion]
    exact Dev.L44.setmult_prod Sigma.fst Finset.univ _ Ts (fun j _ => hTs j)
      (fun j _ j' _ h => hdisj j j' h)
  calc relrk n α P Finset.univ (∑ i, (Gs i).prod)
      ≤ ∑ i, relrk n α P Finset.univ (Gs i).prod := hL.1 Finset.univ s _ hsm
    _ ≤ ∑ _i : Fin s, 2 * (n : ℝ) ^ (-(m / 2)) :=
        Finset.sum_le_sum (fun i _ => h1 _ (hSM i) (hT i))
    _ = 2 * (s : ℝ) * (n : ℝ) ^ (-(m / 2)) := by simp; ring

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_4_4 := @SetMultCost.chk_lemma_4_4
