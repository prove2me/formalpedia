-- Prove2me | solution 1 for SublinearPauli.Fidelity.median_of_means_success
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:32.680735+00:00
-- url     : https://prove2.me/submissions/04aad84a-9819-4cfa-aa7b-ef418fc89c63

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear SublinearPauli.Fidelity

lemma momAux_countP_ofFn : ∀ {K : ℕ} (x : Fin K → ℝ) (p : ℝ → Bool),
    (List.ofFn x).countP p = (Finset.univ.filter (fun i => p (x i) = true)).card := by
  intro K
  induction K with
  | zero => intro x p; simp
  | succ K ih =>
    intro x p
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.card_filter_univ_succ']
    split_ifs <;> simp_all [add_comm]

lemma momAux_median_count {m : ℕ} (x : Fin (2 * m + 1) → ℝ) (μ ε : ℝ)
    (h : ε < |median x - μ|) :
    m + 1 ≤ (Finset.univ.filter (fun i => ε < |x i - μ|)).card := by
  set L := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b)) with hL
  have hlen : L.length = 2 * m + 1 := by simp [hL]
  have hsort : L.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by
        rcases le_total a b with hab | hab <;> simp [hab]) _
  have hperm : L.Perm (List.ofFn x) := List.mergeSort_perm _ _
  have hm : m < L.length := by omega
  have hmed : median x = L[m] := by
    unfold median
    have hidx : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    rfl
  have hmono : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with h' | h'
    · subst h'; exact le_rfl
    · have := List.pairwise_iff_getElem.1 hsort i j hi hj h'
      simpa using this
  rw [hmed] at h
  rcases lt_abs.1 h with h1 | h1
  · -- many entries above μ + ε
    have hc : ∀ a ∈ L.drop m, decide (μ + ε < a) = true := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.getElem_drop]
      have := hmono m (m + j) hm (by simp at hj; omega) (by omega)
      simp only [decide_eq_true_eq]
      linarith
    have h2 : (L.drop m).countP (fun a => decide (μ + ε < a)) = (L.drop m).length :=
      List.countP_eq_length.2 hc
    have h3 : (L.drop m).countP (fun a => decide (μ + ε < a)) ≤
        L.countP (fun a => decide (μ + ε < a)) := (List.drop_sublist m L).countP_le
    rw [hperm.countP_eq, momAux_countP_ofFn] at h3
    rw [h2, List.length_drop, hlen] at h3
    calc m + 1 ≤ (Finset.univ.filter (fun i => decide (μ + ε < x i) = true)).card := by omega
      _ ≤ _ := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        intro hi
        rw [lt_abs]; left; linarith
  · have hc : ∀ a ∈ L.take (m + 1), decide (a < μ - ε) = true := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.getElem_take]
      simp at hj
      have := hmono j m (by omega) hm (by omega)
      simp only [decide_eq_true_eq]
      linarith
    have h2 : (L.take (m + 1)).countP (fun a => decide (a < μ - ε)) = (L.take (m + 1)).length :=
      List.countP_eq_length.2 hc
    have h3 : (L.take (m + 1)).countP (fun a => decide (a < μ - ε)) ≤
        L.countP (fun a => decide (a < μ - ε)) := (List.take_sublist (m + 1) L).countP_le
    rw [hperm.countP_eq, momAux_countP_ofFn] at h3
    rw [h2, List.length_take, hlen] at h3
    calc m + 1 ≤ (Finset.univ.filter (fun i => decide (x i < μ - ε) = true)).card := by omega
      _ ≤ _ := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        intro hi
        rw [lt_abs]; right; linarith

lemma momAux_sum_prod_mul {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    (P : R → ℝ) (f : ι → R → ℝ) :
    ∑ w : ι → R, (∏ i, P (w i)) * ∏ i, f i (w i) = ∏ i, ∑ r, P r * f i r := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

lemma momAux_block_second_moment {R : Type} [Fintype R] (P : R → ℝ) (hP1 : ∑ r, P r = 1)
    (Z : R → ℝ) (hZ : ∑ r, P r * Z r = 0) (b : ℕ) :
    ∑ w : Fin b → R, (∏ j, P (w j)) * (∑ j, Z (w j)) ^ 2 = b * ∑ r, P r * Z r ^ 2 := by
  have key : ∀ j l : Fin b, ∑ w : Fin b → R, (∏ i, P (w i)) * (Z (w j) * Z (w l)) =
      if j = l then ∑ r, P r * Z r ^ 2 else 0 := by
    intro j l
    have hrw : ∀ w : Fin b → R, Z (w j) * Z (w l) =
        ∏ i, ((if i = j then Z (w i) else 1) * (if i = l then Z (w i) else 1)) := by
      intro w
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    simp_rw [hrw]
    rw [momAux_sum_prod_mul P (fun i r => (if i = j then Z r else 1) * (if i = l then Z r else 1))]
    split_ifs with hjl
    · subst hjl
      rw [Finset.prod_eq_single j]
      · simp only [if_true]
        refine Finset.sum_congr rfl fun r _ => by ring
      · intro i _ hij
        simp [hij, hP1]
      · simp
    · apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [if_true, hjl, if_false, mul_one]
      exact hZ
  have hsq : ∀ w : Fin b → R, (∑ j, Z (w j)) ^ 2 = ∑ j, ∑ l, Z (w j) * Z (w l) := by
    intro w; rw [sq, Finset.sum_mul_sum]
  calc ∑ w : Fin b → R, (∏ j, P (w j)) * (∑ j, Z (w j)) ^ 2
      = ∑ j, ∑ l, ∑ w : Fin b → R, (∏ i, P (w i)) * (Z (w j) * Z (w l)) := by
        simp_rw [hsq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = b * ∑ r, P r * Z r ^ 2 := by
        simp_rw [key]
        simp

lemma momAux_block_bad {R : Type} [Fintype R] (P : R → ℝ) (hP0 : ∀ r, 0 ≤ P r)
    (hP1 : ∑ r, P r = 1) (Y : R → ℝ) (μ V ε : ℝ) (hμ : ∑ r, P r * Y r = μ)
    (hV : ∑ r, P r * (Y r - μ) ^ 2 ≤ V) (hε : 0 < ε) (b : ℕ) (hb : 0 < b)
    (hbV : 3 * V ≤ (b : ℝ) * ε ^ 2) :
    ∑ w : Fin b → R, (∏ j, P (w j)) *
      (if ε < |(1 / (b : ℝ)) * ∑ j, Y (w j) - μ| then (1 : ℝ) else 0) ≤ 1 / 3 := by
  set Z : R → ℝ := fun r => Y r - μ with hZdef
  have hZ : ∑ r, P r * Z r = 0 := by
    simp only [hZdef, mul_sub, Finset.sum_sub_distrib, hμ, ← Finset.sum_mul, hP1]; ring
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : 0 < ((b : ℝ) * ε) ^ 2 := by positivity
  have hpt : ∀ w : Fin b → R, (if ε < |(1 / (b : ℝ)) * ∑ j, Y (w j) - μ| then (1 : ℝ) else 0)
      ≤ (∑ j, Z (w j)) ^ 2 / ((b : ℝ) * ε) ^ 2 := by
    intro w
    have hS : (1 / (b : ℝ)) * ∑ j, Y (w j) - μ = (1 / (b : ℝ)) * ∑ j, Z (w j) := by
      simp only [hZdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    split_ifs with h
    · rw [hS, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / b)] at h
      rw [le_div_iff₀ hD, one_mul]
      have h' : (b : ℝ) * ε < |∑ j, Z (w j)| := by
        have := mul_lt_mul_of_pos_left h hbpos
        rwa [← mul_assoc, mul_one_div_cancel hbpos.ne', one_mul] at this
      have hbe : 0 < (b : ℝ) * ε := by positivity
      nlinarith [sq_abs (∑ j, Z (w j)), abs_nonneg (∑ j, Z (w j))]
    · positivity
  have hS2 : ∑ r, P r * Z r ^ 2 ≤ V := hV
  calc ∑ w : Fin b → R, (∏ j, P (w j)) *
        (if ε < |(1 / (b : ℝ)) * ∑ j, Y (w j) - μ| then (1 : ℝ) else 0)
      ≤ ∑ w : Fin b → R, (∏ j, P (w j)) * ((∑ j, Z (w j)) ^ 2 / ((b : ℝ) * ε) ^ 2) :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hpt w) (Finset.prod_nonneg fun j _ => hP0 _)
    _ = (∑ w : Fin b → R, (∏ j, P (w j)) * (∑ j, Z (w j)) ^ 2) / ((b : ℝ) * ε) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => by ring
    _ = (b * ∑ r, P r * Z r ^ 2) / ((b : ℝ) * ε) ^ 2 := by
        rw [momAux_block_second_moment P hP1 Z hZ b]
    _ ≤ 1 / 3 := by
        rw [div_le_iff₀ hD]
        nlinarith [mul_le_mul_of_nonneg_left hS2 hbpos.le]

lemma momAux_numeric (m : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hm : 9 * Real.log (1 / δ) ≤ m) :
    (4 / 3 : ℝ) ^ (2 * m + 1) / 2 ^ (m + 1) ≤ δ := by
  have h1 : (4 / 3 : ℝ) ^ (2 * m + 1) / 2 ^ (m + 1) = 2 / 3 * (8 / 9 : ℝ) ^ m := by
    have e1 : (4 / 3 : ℝ) ^ (2 * m + 1) = 4 / 3 * ((8 / 9 : ℝ) ^ m * 2 ^ m) := by
      rw [← mul_pow, pow_succ, pow_mul]; norm_num; ring
    rw [e1, pow_succ]
    field_simp
    ring
  rw [h1]
  have h2 : (8 / 9 : ℝ) ≤ Real.exp (-1 / 9) := by
    have := Real.add_one_le_exp (-1 / 9 : ℝ); linarith
  have h3 : (8 / 9 : ℝ) ^ m ≤ Real.exp (-1 / 9) ^ m :=
    pow_le_pow_left₀ (by norm_num) h2 m
  rw [← Real.exp_nat_mul] at h3
  have h4 : Real.exp (m * (-1 / 9)) ≤ δ := by
    have hl : Real.log (1 / δ) = - Real.log δ := by
      rw [one_div, Real.log_inv]
    have : (m : ℝ) * (-1 / 9) ≤ Real.log δ := by
      rw [hl] at hm; linarith
    calc Real.exp (m * (-1 / 9)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 this
      _ = δ := Real.exp_log hδ0
  have h5 : 0 ≤ (8 / 9 : ℝ) ^ m := by positivity
  nlinarith

theorem solution {R : Type} [Fintype R] (P : R → ℝ) (hP0 : ∀ r, 0 ≤ P r)
    (hP1 : ∑ r, P r = 1) (Y : R → ℝ) (μ V ε δ : ℝ) (hμ : ∑ r, P r * Y r = μ)
    (hV : ∑ r, P r * (Y r - μ) ^ 2 ≤ V) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (b : ℕ) (hb : 0 < b) (hbV : 3 * V ≤ (b : ℝ) * ε ^ 2) :
    1 - δ ≤ ∑ ω : Fin (numBlocks δ) → Fin b → R, (∏ i, ∏ j, P (ω i j)) *
      (if |median (fun i => (1 / (b : ℝ)) * ∑ j, Y (ω i j)) - μ| ≤ ε then 1 else 0) := by
  set m := ⌈9 * Real.log (1 / δ)⌉₊ with hmdef
  have hmle : 9 * Real.log (1 / δ) ≤ (m : ℝ) := Nat.le_ceil _
  set bm : (Fin b → R) → ℝ := fun w => (1 / (b : ℝ)) * ∑ j, Y (w j) with hbm
  set Pb : (Fin b → R) → ℝ := fun w => ∏ j, P (w j) with hPb
  set g : (Fin b → R) → ℝ := fun w => if ε < |bm w - μ| then 2 else 1 with hg
  set q := ∑ w, Pb w * (if ε < |bm w - μ| then (1 : ℝ) else 0) with hqdef
  have hq : q ≤ 1 / 3 := momAux_block_bad P hP0 hP1 Y μ V ε hμ hV hε b hb hbV
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => hP0 _) (by split_ifs <;> norm_num)
  have hPb1 : ∑ w, Pb w = 1 := by
    simp only [hPb]
    rw [← Fintype.prod_sum (fun (_ : Fin b) (r : R) => P r)]
    simp [hP1]
  have hPg : ∑ w, Pb w * g w = 1 + q := by
    have : ∑ w, Pb w * g w = ∑ w, Pb w + q := by
      rw [hqdef, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hg]; split_ifs <;> ring
    rw [this, hPb1]
  have htot : ∑ ω : Fin (numBlocks δ) → Fin b → R, ∏ i, ∏ j, P (ω i j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (numBlocks δ)) (w : Fin b → R) => ∏ j, P (w j))]
    have : ∀ _i : Fin (numBlocks δ), ∑ w : Fin b → R, ∏ j, P (w j) = 1 := fun _ => hPb1
    exact Finset.prod_eq_one (fun i _ => this i)
  -- pointwise bound on the failure indicator
  have hpt : ∀ ω : Fin (numBlocks δ) → Fin b → R,
      (if ε < |median (fun i => bm (ω i)) - μ| then (1 : ℝ) else 0) ≤
        (∏ i, g (ω i)) / 2 ^ (m + 1) := by
    intro ω
    have hprod : ∏ i, g (ω i) =
        2 ^ (Finset.univ.filter (fun i => ε < |bm (ω i) - μ|)).card := by
      simp only [hg]
      rw [Finset.prod_ite]
      simp
    split_ifs with h
    · have hc := momAux_median_count (m := m) (fun i => bm (ω i)) μ ε h
      rw [hprod, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hc
    · positivity
  have hF : ∑ ω : Fin (numBlocks δ) → Fin b → R, (∏ i, ∏ j, P (ω i j)) *
      (if ε < |median (fun i => bm (ω i)) - μ| then (1 : ℝ) else 0) ≤ δ := by
    calc _ ≤ ∑ ω : Fin (numBlocks δ) → Fin b → R, (∏ i, ∏ j, P (ω i j)) *
          ((∏ i, g (ω i)) / 2 ^ (m + 1)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω)
            (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hP0 _)
      _ = (∏ _i : Fin (numBlocks δ), ∑ w, Pb w * g w) / 2 ^ (m + 1) := by
          rw [Fintype.prod_sum (fun (_ : Fin (numBlocks δ)) (w : Fin b → R) => Pb w * g w),
            Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = (1 + q) ^ (2 * m + 1) / 2 ^ (m + 1) := by
          rw [hPg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rfl
      _ ≤ (4 / 3 : ℝ) ^ (2 * m + 1) / 2 ^ (m + 1) := by
          gcongr; linarith
      _ ≤ δ := momAux_numeric m δ hδ0 hmle
  have hsplit : ∀ ω : Fin (numBlocks δ) → Fin b → R,
      (∏ i, ∏ j, P (ω i j)) *
        (if |median (fun i => (1 / (b : ℝ)) * ∑ j, Y (ω i j)) - μ| ≤ ε then (1 : ℝ) else 0) =
      (∏ i, ∏ j, P (ω i j)) - (∏ i, ∏ j, P (ω i j)) *
        (if ε < |median (fun i => bm (ω i)) - μ| then (1 : ℝ) else 0) := by
    intro ω
    simp only [hbm]
    by_cases h1 : |median (fun i => (1 / (b : ℝ)) * ∑ j, Y (ω i j)) - μ| ≤ ε
    · rw [if_pos h1, if_neg (not_lt.2 h1)]; ring
    · rw [if_neg h1, if_pos (not_le.1 h1)]; ring
  rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_sub_distrib, htot]
  linarith
