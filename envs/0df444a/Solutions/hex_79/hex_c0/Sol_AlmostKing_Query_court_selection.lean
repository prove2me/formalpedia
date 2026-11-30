-- Prove2me | solution 1 for AlmostKing.Query.court_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:55.161173+00:00
-- url     : https://prove2.me/submissions/fa6d6306-5a85-46a5-9be9-2af1ccee18e1

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity
namespace CSAux
open Classical
open AlmostKing.Query
variable {V : Type} [Fintype V]
noncomputable def deg (D : Digraph V) (x : V) (U : Finset V) : ℕ := (U.filter (fun y => D.Adj x y)).card
noncomputable def unc (D : Digraph V) (Y P : Finset V) : Finset V :=
  Y.filter (fun y => ¬ ∃ x ∈ P, D.Adj x y)
lemma edgeCount_eq_sum (D : Digraph V) (B U : Finset V) :
    edgeCount D.Adj B U = ∑ x ∈ B, deg D x U := by
  unfold edgeCount crossing deg
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_filter]
lemma bad_small {D : Digraph V} {ξ q : ℝ} {X Y U : Finset V}
    (h : IsLowerRegular D.Adj ξ q X Y) (hξ : 0 < ξ) (hU : U ⊆ Y)
    (hUc : ξ * Y.card ≤ U.card) :
    ((X.filter (fun x => (deg D x U : ℝ) < (1 - ξ) * q * U.card)).card : ℝ) < ξ * X.card := by
  by_contra hc
  push Not at hc
  set B := X.filter (fun x => (deg D x U : ℝ) < (1 - ξ) * q * U.card) with hB
  have hreg := h.2.2.2 B (Finset.filter_subset _ _) U hU hc hUc
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast h.2.1.card_pos
  have hBpos : 0 < B.card := by
    have : (0:ℝ) < B.card := lt_of_lt_of_le (mul_pos hξ hXpos) hc
    exact_mod_cast this
  have hne : B.Nonempty := Finset.card_pos.mp hBpos
  rw [edgeCount_eq_sum] at hreg
  push_cast at hreg
  have hlt : ∑ x ∈ B, (deg D x U : ℝ) < ∑ x ∈ B, (1 - ξ) * q * U.card :=
    Finset.sum_lt_sum_of_nonempty hne (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  nlinarith
lemma unc_insert (D : Digraph V) (Y P : Finset V) (x : V) :
    unc D Y (insert x P) = (unc D Y P).filter (fun y => ¬ D.Adj x y) := by
  ext y; simp [unc, Finset.mem_filter]; tauto
lemma unc_anti (D : Digraph V) (Y : Finset V) {P Z : Finset V} (h : P ⊆ Z) :
    unc D Y Z ⊆ unc D Y P := by
  intro y hy
  simp only [unc, Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, fun ⟨x, hx, hxy⟩ => hy.2 ⟨x, h hx, hxy⟩⟩
lemma unc_empty (D : Digraph V) (Y : Finset V) : unc D Y ∅ = Y := by
  ext y; simp [unc]
lemma cov_add_unc [DecidableEq V] (D : Digraph V) (Y Z : Finset V) :
    ((outNbhdSet D Z) ∩ Y).card + (unc D Y Z).card = Y.card := by
  have h1 : (outNbhdSet D Z) ∩ Y = Y.filter (fun y => ∃ x ∈ Z, D.Adj x y) := by
    ext y; simp [outNbhdSet, Finset.mem_filter, and_comm]
  rw [h1, unc, Finset.card_filter_add_card_filter_not]
lemma greedy (D : Digraph V) (Y Z : Finset V) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ n : ℕ, ∀ P ⊆ Z, (Z \ P).card = n →
      ((unc D Y P).card : ℝ) ≤ (1 - c) ^ P.card * Y.card →
      ∃ P', P ⊆ P' ∧ P' ⊆ Z ∧ ((unc D Y P').card : ℝ) ≤ (1 - c) ^ P'.card * Y.card ∧
        ∀ x ∈ Z, x ∉ P' → (deg D x (unc D Y P') : ℝ) < c * (unc D Y P').card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPZ hn hP
  by_cases hall : ∀ x ∈ Z, x ∉ P → (deg D x (unc D Y P) : ℝ) < c * (unc D Y P).card
  · exact ⟨P, subset_rfl, hPZ, hP, hall⟩
  push Not at hall
  obtain ⟨x, hxZ, hxP, hdeg⟩ := hall
  have hx : x ∈ Z \ P := Finset.mem_sdiff.mpr ⟨hxZ, hxP⟩
  have hsub : insert x P ⊆ Z := Finset.insert_subset hxZ hPZ
  have hcard : (Z \ insert x P).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    refine ⟨Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _), ?_⟩
    intro h
    have := h hx
    simp at this
  have hP1 : ((unc D Y (insert x P)).card : ℝ) ≤ (1 - c) ^ (insert x P).card * Y.card := by
    rw [Finset.card_insert_of_notMem hxP, unc_insert]
    have hsplit := Finset.card_filter_add_card_filter_not (s := unc D Y P) (fun y => D.Adj x y)
    have hsplit' : ((unc D Y P).filter (fun y => ¬ D.Adj x y)).card + deg D x (unc D Y P)
        = (unc D Y P).card := by unfold deg; omega
    have hr : (((unc D Y P).filter (fun y => ¬ D.Adj x y)).card : ℝ)
        = (unc D Y P).card - deg D x (unc D Y P) := by
      have : (((unc D Y P).filter (fun y => ¬ D.Adj x y)).card : ℝ) + (deg D x (unc D Y P) : ℝ)
        = (unc D Y P).card := by exact_mod_cast hsplit'
      linarith
    rw [hr, pow_succ]
    have h1c : 0 ≤ 1 - c := by linarith
    calc ((unc D Y P).card : ℝ) - deg D x (unc D Y P) ≤ (1 - c) * (unc D Y P).card := by linarith
      _ ≤ (1 - c) * ((1 - c) ^ P.card * Y.card) := mul_le_mul_of_nonneg_left hP h1c
      _ = (1 - c) ^ P.card * (1 - c) * Y.card := by ring
  obtain ⟨P', h1, h2, h3, h4⟩ := ih _ hcard (insert x P) hsub rfl hP1
  exact ⟨P', (Finset.subset_insert _ _).trans h1, h2, h3, h4⟩
lemma count_super [DecidableEq V] (X S : Finset V) (L : ℕ) (hS : S ⊆ X) :
    ((X.powersetCard L).filter (fun A => S ⊆ A)).card ≤ (X.card - S.card).choose (L - S.card) := by
  have : ((X.powersetCard L).filter (fun A => S ⊆ A)).card ≤
      ((X \ S).powersetCard (L - S.card)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A \ S)
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
      refine ⟨Finset.sdiff_subset_sdiff hA.1.1 subset_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]
    · intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA hB
      have e1 : A = (A \ S) ∪ S := (Finset.sdiff_union_of_subset hA.2).symm
      have e2 : B = (B \ S) ∪ S := (Finset.sdiff_union_of_subset hB.2).symm
      rw [e1, e2]; simp only at hAB; rw [hAB]
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS] at this
  exact this
lemma desc_ratio (L N : ℕ) (hLN : L ≤ N) :
    ∀ j : ℕ, L.descFactorial j * N ^ j ≤ N.descFactorial j * L ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (L - j) * N ≤ (N - j) * L := by
      rcases le_or_gt L j with h | h
      · simp [Nat.sub_eq_zero_of_le h]
      · have : j ≤ N := by omega
        zify [h.le, this]
        nlinarith
    calc (L - j) * L.descFactorial j * (N ^ j * N)
        = (L.descFactorial j * N ^ j) * ((L - j) * N) := by ring
      _ ≤ (N.descFactorial j * L ^ j) * ((N - j) * L) := Nat.mul_le_mul ih h2
      _ = (N - j) * N.descFactorial j * (L ^ j * L) := by ring
lemma choose_ratio (L N j : ℕ) (hj : j ≤ L) (hLN : L ≤ N) (hN : 0 < N) :
    ((N - j).choose (L - j) : ℝ) ≤ (N.choose L : ℝ) * ((L : ℝ) / N) ^ j := by
  have hm := Nat.choose_mul (n := N) (k := L) (s := j) hj
  have hpos : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hLN)
  have hd := desc_ratio L N hLN j
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hd' : ((L.choose j : ℝ)) * (N : ℝ) ^ j ≤ (N.choose j : ℝ) * (L : ℝ) ^ j := by
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have : ((j.factorial * L.choose j * N ^ j : ℕ) : ℝ) ≤ ((j.factorial * N.choose j * L ^ j : ℕ) : ℝ) := by
      exact_mod_cast hd
    push_cast at this
    nlinarith
  have hm' : (N.choose L : ℝ) * L.choose j = N.choose j * (N - j).choose (L - j) := by
    exact_mod_cast hm
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hNr j)]
  have hNj : (0:ℝ) ≤ (N:ℝ) ^ j := (pow_pos hNr j).le
  have hCL : (0:ℝ) ≤ N.choose L := by positivity
  have key : (N.choose j : ℝ) * (((N - j).choose (L - j) : ℝ) * (N:ℝ) ^ j)
      ≤ (N.choose j : ℝ) * ((N.choose L : ℝ) * (L:ℝ) ^ j) := by
    calc (N.choose j : ℝ) * (((N - j).choose (L - j) : ℝ) * (N:ℝ) ^ j)
        = (N.choose L : ℝ) * ((L.choose j : ℝ) * (N:ℝ) ^ j) := by rw [← mul_assoc, ← hm']; ring
      _ ≤ (N.choose L : ℝ) * ((N.choose j : ℝ) * (L : ℝ) ^ j) := mul_le_mul_of_nonneg_left hd' hCL
      _ = (N.choose j : ℝ) * ((N.choose L : ℝ) * (L:ℝ) ^ j) := by ring
  exact le_of_mul_le_mul_left key hpos
lemma super_bound [DecidableEq V] (X S : Finset V) (L : ℕ) (hS : S ⊆ X) (hLN : L ≤ X.card)
    (hN : 0 < X.card) :
    ((((X.powersetCard L).filter (fun A => S ⊆ A)).card : ℕ) : ℝ)
      ≤ (X.card.choose L : ℝ) * ((L : ℝ) / X.card) ^ S.card := by
  by_cases hj : S.card ≤ L
  · have h1 := count_super X S L hS
    have h2 := choose_ratio L X.card S.card hj hLN hN
    exact (Nat.cast_le.mpr h1).trans h2
  · have : (X.powersetCard L).filter (fun A => S ⊆ A) = ∅ := by
      apply Finset.filter_false_of_mem
      intro A hA hSA
      have := Finset.card_le_card hSA
      rw [(Finset.mem_powersetCard.mp hA).2] at this
      exact hj this
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
lemma bad_count [DecidableEq V] (D : Digraph V) (X Y : Finset V) (η ξ q : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) (hξ0 : 0 < ξ) (hξη : ξ ≤ η) (hξh : ξ ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hreg : IsLowerRegular D.Adj ξ q X Y) (L g m : ℕ) (hL : L ≤ X.card)
    (hg : ∀ k : ℕ, (k : ℝ) < 2 * Real.log (1 / η) / q → k ≤ g)
    (hm : (m : ℝ) + 2 * Real.log (1 / η) / q ≤ η * L) :
    ((((X.powersetCard L).filter (fun A => ∃ Z ⊆ A, η * L ≤ (Z.card : ℝ) ∧
        (((outNbhdSet D Z) ∩ Y).card : ℝ) < (1 - η) * Y.card)).card : ℕ) : ℝ)
      ≤ (X.card.choose L : ℝ) * ((g + 1) * Real.exp L * ((ξ * L) ^ m / m.factorial)) := by
  set N := X.card with hNdef
  have hN : 0 < N := hreg.2.1.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hreg.2.2.1.card_pos
  set W : Finset V → Finset V := fun P => if ξ * Y.card ≤ (unc D Y P).card then
      (X.filter (fun x => (deg D x (unc D Y P) : ℝ) < (1 - ξ) * q * (unc D Y P).card)) \ P
      else ∅ with hW
  have hWX : ∀ P, W P ⊆ X \ P := by
    intro P; simp only [hW]; split_ifs
    · exact Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) subset_rfl
    · exact Finset.empty_subset _
  have hWc : ∀ P, ((W P).card : ℝ) ≤ ξ * N := by
    intro P; simp only [hW]; split_ifs with h
    · have h1 := bad_small (U := unc D Y P) hreg hξ0 (Finset.filter_subset _ _) h
      have h2 : ((X.filter (fun x => (deg D x (unc D Y P) : ℝ) < (1 - ξ) * q * (unc D Y P).card) \ P).card : ℝ)
          ≤ (X.filter (fun x => (deg D x (unc D Y P) : ℝ) < (1 - ξ) * q * (unc D Y P).card)).card := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      linarith
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  set Bad := (X.powersetCard L).filter (fun A => ∃ Z ⊆ A, η * L ≤ (Z.card : ℝ) ∧
        (((outNbhdSet D Z) ∩ Y).card : ℝ) < (1 - η) * Y.card) with hBad
  set U := (Finset.range (g + 1)).biUnion (fun k => (X.powersetCard k).biUnion (fun P =>
      ((W P).powersetCard m).biUnion (fun T => (X.powersetCard L).filter (fun A => P ∪ T ⊆ A))))
    with hU
  have hsub : Bad ⊆ U := by
    intro A hA
    rw [hBad, Finset.mem_filter] at hA
    obtain ⟨hAL, Z, hZA, hZc, hcov⟩ := hA
    have hAX := (Finset.mem_powersetCard.mp hAL).1
    have hca := cov_add_unc D Y Z
    have hca' : (((outNbhdSet D Z) ∩ Y).card : ℝ) + (unc D Y Z).card = Y.card := by exact_mod_cast hca
    have hunc : η * Y.card < (unc D Y Z).card := by linarith
    have hc0 : 0 ≤ (1 - ξ) * q := by nlinarith
    have hc1 : (1 - ξ) * q ≤ 1 := by nlinarith
    obtain ⟨P, -, hPZ, hPu, hPdeg⟩ := greedy D Y Z ((1 - ξ) * q) hc0 hc1 _ ∅
      (Finset.empty_subset _) rfl (by rw [unc_empty]; simp)
    have hu2 : ((unc D Y Z).card : ℝ) ≤ (unc D Y P).card := by
      exact_mod_cast Finset.card_le_card (unc_anti D Y hPZ)
    have hexp : (1 - (1 - ξ) * q) ^ P.card ≤ Real.exp (-((1 - ξ) * q * P.card)) := by
      rw [show -((1 - ξ) * q * P.card) = (P.card : ℝ) * (-((1 - ξ) * q)) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by linarith)
      have := Real.add_one_le_exp (-((1 - ξ) * q)); linarith
    have hlt : η < Real.exp (-((1 - ξ) * q * P.card)) := by
      have : η * Y.card < Real.exp (-((1 - ξ) * q * P.card)) * Y.card := by
        calc η * Y.card < (unc D Y P).card := by linarith
          _ ≤ (1 - (1 - ξ) * q) ^ P.card * Y.card := hPu
          _ ≤ _ := mul_le_mul_of_nonneg_right hexp hYpos.le
      exact lt_of_mul_lt_mul_right this hYpos.le
    have hlog : Real.log η < -((1 - ξ) * q * P.card) := by
      rw [Real.log_lt_iff_lt_exp hη0]; exact hlt
    have hlog1 : Real.log (1 / η) = - Real.log η := by rw [one_div, Real.log_inv]
    have hPc : (P.card : ℝ) < 2 * Real.log (1 / η) / q := by
      rw [lt_div_iff₀ hq0, hlog1]
      have hPn : (0:ℝ) ≤ P.card := by positivity
      have : q * P.card / 2 ≤ (1 - ξ) * q * P.card := by nlinarith [mul_nonneg hq0.le hPn]
      linarith
    have hPg := hg _ hPc
    have hZP : m ≤ (Z \ P).card := by
      have h1 : ((Z \ P).card : ℝ) = Z.card - P.card := by
        rw [Finset.card_sdiff_of_subset hPZ]; push_cast [Finset.card_le_card hPZ]; ring
      have : (m : ℝ) ≤ (Z \ P).card := by rw [h1]; linarith
      exact_mod_cast this
    obtain ⟨T, hTZ, hTc⟩ := Finset.exists_subset_card_eq hZP
    have hTW : T ⊆ W P := by
      have hcond : ξ * Y.card ≤ (unc D Y P).card := by nlinarith
      intro x hx
      simp only [hW, if_pos hcond]
      have hx' := hTZ hx
      rw [Finset.mem_sdiff] at hx' ⊢
      exact ⟨Finset.mem_filter.mpr ⟨hAX (hZA hx'.1), hPdeg x hx'.1 hx'.2⟩, hx'.2⟩
    rw [hU, Finset.mem_biUnion]
    refine ⟨P.card, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨P, Finset.mem_powersetCard.mpr ⟨hPZ.trans (hZA.trans hAX), rfl⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTW, hTc⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hAL, Finset.union_subset (hPZ.trans hZA) ?_⟩
    exact hTZ.trans (Finset.sdiff_subset.trans hZA)
  have hcardU : (Bad.card : ℝ) ≤ ∑ k ∈ Finset.range (g + 1), ∑ P ∈ X.powersetCard k,
      ∑ T ∈ (W P).powersetCard m, ((((X.powersetCard L).filter (fun A => P ∪ T ⊆ A)).card : ℕ) : ℝ) := by
    have h1 : Bad.card ≤ U.card := Finset.card_le_card hsub
    have h2 : U.card ≤ ∑ k ∈ Finset.range (g + 1), ∑ P ∈ X.powersetCard k,
      ∑ T ∈ (W P).powersetCard m, ((X.powersetCard L).filter (fun A => P ∪ T ⊆ A)).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun P _ => ?_)
      exact Finset.card_biUnion_le
    have := h1.trans h2
    exact_mod_cast this
  set B : ℝ := (ξ * N) ^ m / m.factorial with hB
  have hstep : ∀ k ∈ Finset.range (g + 1), (∑ P ∈ X.powersetCard k,
      ∑ T ∈ (W P).powersetCard m, ((((X.powersetCard L).filter (fun A => P ∪ T ⊆ A)).card : ℕ) : ℝ))
      ≤ (N.choose L : ℝ) * Real.exp L * ((ξ * L) ^ m / m.factorial) := by
    intro k _
    have hinner : ∀ P ∈ X.powersetCard k, (∑ T ∈ (W P).powersetCard m,
        ((((X.powersetCard L).filter (fun A => P ∪ T ⊆ A)).card : ℕ) : ℝ))
        ≤ B * ((N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m)) := by
      intro P hP
      have hPX := (Finset.mem_powersetCard.mp hP)
      have hT : ∀ T ∈ (W P).powersetCard m,
          ((((X.powersetCard L).filter (fun A => P ∪ T ⊆ A)).card : ℕ) : ℝ)
          ≤ (N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m) := by
        intro T hT
        have hTW := (Finset.mem_powersetCard.mp hT)
        have hTX : T ⊆ X \ P := hTW.1.trans (hWX P)
        have hdisj : Disjoint P T := by
          rw [Finset.disjoint_left]; intro x hxP hxT
          exact (Finset.mem_sdiff.mp (hTX hxT)).2 hxP
        have hPT : P ∪ T ⊆ X := Finset.union_subset hPX.1 (hTX.trans Finset.sdiff_subset)
        have hc : (P ∪ T).card = k + m := by
          rw [Finset.card_union_of_disjoint hdisj, hPX.2, hTW.2]
        have := super_bound X (P ∪ T) L hPT hL hN
        rw [hc] at this; exact this
      calc _ ≤ ∑ T ∈ (W P).powersetCard m, (N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m) :=
            Finset.sum_le_sum hT
        _ = ((W P).card.choose m : ℝ) * ((N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ B * ((N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc ((W P).card.choose m : ℝ) ≤ ((W P).card : ℝ) ^ m / m.factorial :=
                  Nat.choose_le_pow_div m _
              _ ≤ B := by
                  rw [hB]; gcongr; exact hWc P
    calc _ ≤ ∑ P ∈ X.powersetCard k, B * ((N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m)) :=
          Finset.sum_le_sum hinner
      _ = (N.choose k : ℝ) * (B * ((N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ k / k.factorial) * (B * ((N.choose L : ℝ) * ((L : ℝ) / N) ^ (k + m))) := by
          apply mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k N) (by positivity)
      _ = (N.choose L : ℝ) * ((L : ℝ) ^ k / k.factorial) * ((ξ * L) ^ m / m.factorial) := by
          rw [hB, div_pow, pow_add, pow_add, mul_pow, mul_pow]
          have h1 : (N : ℝ) ^ k ≠ 0 := pow_ne_zero _ hNr.ne'
          have h2 : (N : ℝ) ^ m ≠ 0 := pow_ne_zero _ hNr.ne'
          field_simp
      _ ≤ (N.choose L : ℝ) * Real.exp L * ((ξ * L) ^ m / m.factorial) := by
          gcongr; exact Real.pow_div_factorial_le_exp _ (by positivity) k
  calc (Bad.card : ℝ) ≤ _ := hcardU
    _ ≤ ∑ k ∈ Finset.range (g + 1), (N.choose L : ℝ) * Real.exp L * ((ξ * L) ^ m / m.factorial) :=
        Finset.sum_le_sum hstep
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
lemma arith (η q L : ℝ) (g m : ℕ) (hη0 : 0 < η) (hη1 : η < 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hL : (4 * Real.log (1 / η) + 2) / η / q ≤ L)
    (hg : (g : ℝ) ≤ 2 * Real.log (1 / η) / q) (hm : m = ⌈η * L / 2⌉₊) :
    (m : ℝ) + 2 * Real.log (1 / η) / q ≤ η * L ∧
    ((g : ℝ) + 1) * Real.exp L * ((η / (2 * Real.exp 1) * Real.exp (-6 / η) * L) ^ m / m.factorial)
      ≤ Real.exp (-L) := by
  set l1 := Real.log (1 / η) with hl1
  have hl1pos : 0 < l1 := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hη0, hη1⟩)
  have hKq : (4 * l1 + 2) / η / q = (4 * l1 + 2) / (η * q) := by rw [div_div]
  rw [hKq, div_le_iff₀ (mul_pos hη0 hq0)] at hL
  have hinvq : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  have ha : 2 * l1 / q + 1 ≤ η * L / 2 := by
    have e1 : 2 * l1 / q + 1 / q ≤ η * L / 2 := by
      rw [← add_div, div_le_iff₀ hq0]; nlinarith
    linarith
  have hL0 : 0 < L := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hη0 hq0]
  have hmc : (m : ℝ) < η * L / 2 + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  have hmge : η * L / 2 ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil _
  refine ⟨by linarith, ?_⟩
  have hmpos : (0 : ℝ) < m := by
    have : 0 < η * L / 2 := by have := div_nonneg (by positivity : (0:ℝ) ≤ 2 * l1) hq0.le; linarith
    linarith
  have hg1 : (g : ℝ) + 1 ≤ Real.exp L := by
    have : (g : ℝ) ≤ L := by nlinarith
    have := Real.add_one_le_exp L; linarith
  set ξ := η / (2 * Real.exp 1) * Real.exp (-6 / η) with hξ
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hξ0 : 0 ≤ ξ := by positivity
  have hfac : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp _ hmpos.le m
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hmm : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hmpos m
  have hb1 : (ξ * L) ^ m / m.factorial ≤ (ξ * L * Real.exp 1 / m) ^ m := by
    rw [div_pow, div_le_div_iff₀ hmf hmm, mul_pow (ξ * L) (Real.exp 1), ← Real.exp_nat_mul, mul_one]
    rw [div_le_iff₀ hmf] at hfac
    have : 0 ≤ (ξ * L) ^ m := by positivity
    calc (ξ * L) ^ m * (m : ℝ) ^ m ≤ (ξ * L) ^ m * (Real.exp m * m.factorial) :=
          mul_le_mul_of_nonneg_left hfac this
      _ = (ξ * L) ^ m * Real.exp (m) * m.factorial := by ring
  have hb2 : ξ * L * Real.exp 1 / m ≤ Real.exp (-6 / η) := by
    rw [div_le_iff₀ hmpos, hξ]
    have : η / (2 * Real.exp 1) * Real.exp (-6 / η) * L * Real.exp 1
        = Real.exp (-6 / η) * (η * L / 2) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hmge (Real.exp_pos _).le
  have hb3 : (ξ * L * Real.exp 1 / m) ^ m ≤ Real.exp (-6 / η) ^ m :=
    pow_le_pow_left₀ (by positivity) hb2 m
  have hb4 : Real.exp (-6 / η) ^ m ≤ Real.exp (-3 * L) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (m : ℝ) * (-6 / η) = -(6 * m / η) := by ring
    rw [this]
    have h3 : 3 * L ≤ 6 * m / η := by rw [le_div_iff₀ hη0]; nlinarith
    linarith
  have hfin : (ξ * L) ^ m / m.factorial ≤ Real.exp (-3 * L) := hb1.trans (hb3.trans hb4)
  calc ((g : ℝ) + 1) * Real.exp L * ((ξ * L) ^ m / m.factorial)
      ≤ Real.exp L * Real.exp L * Real.exp (-3 * L) := by gcongr
    _ = Real.exp (-L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
lemma good_exists {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) (r : ℕ)
    (groups : Fin r → Finset V) (arcs : Fin r → Fin r → Prop) (η q : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hreg : ∀ i j, arcs i j → IsLowerRegular D.Adj (η / (2 * Real.exp 1) * Real.exp (-6 / η)) q
      (groups i) (groups j))
    (L : ℕ) (hL : (4 * Real.log (1 / η) + 2) / η / q ≤ (L : ℝ)) (hLX : ∀ i, L ≤ (groups i).card)
    (hr : (r : ℝ) < Real.exp L) (i : Fin r) :
    ∃ A : Finset V, A ⊆ groups i ∧ A.card = L ∧
      ∀ j, arcs i j → ∀ Z : Finset V, Z ⊆ A → η * L ≤ (Z.card : ℝ) →
        (1 - η) * ((groups j).card : ℝ) ≤ (((outNbhdSet D Z) ∩ groups j).card : ℝ) := by
  set ξ := η / (2 * Real.exp 1) * Real.exp (-6 / η) with hξ
  set X := groups i with hX
  have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hξ0 : 0 < ξ := by positivity
  have hξη2 : ξ ≤ η / 2 := by
    rw [hξ]
    have h1 : Real.exp (-6 / η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < 6 / η := by positivity
      rw [neg_div]; linarith)
    have h2 : η / (2 * Real.exp 1) ≤ η / 2 := by
      apply div_le_div_of_nonneg_left hη0.le (by norm_num); linarith
    calc η / (2 * Real.exp 1) * Real.exp (-6 / η) ≤ η / (2 * Real.exp 1) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ η / 2 := by rw [mul_one]; exact h2
  have hξη : ξ ≤ η := by linarith
  have hξh : ξ ≤ 1 / 2 := by linarith
  set l1 := Real.log (1 / η) with hl1
  have hl1pos : 0 < l1 := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hη0, hη1⟩)
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  set g := ⌊2 * l1 / q⌋₊ with hgdef
  set m := ⌈η * L / 2⌉₊ with hmdef
  have hgle : (g : ℝ) ≤ 2 * l1 / q := Nat.floor_le (by positivity)
  obtain ⟨har1, har2⟩ := arith η q L g m hη0 hη1 hq0 hq1 hL hgle rfl
  have hg : ∀ k : ℕ, (k : ℝ) < 2 * Real.log (1 / η) / q → k ≤ g := fun k hk =>
    Nat.le_floor hk.le
  set C := X.card.choose L with hC
  have hCpos : (0 : ℝ) < C := by exact_mod_cast Nat.choose_pos (hLX i)
  set Bad : Fin r → Finset (Finset V) := fun j => (X.powersetCard L).filter
    (fun A => ∃ Z ⊆ A, η * L ≤ (Z.card : ℝ) ∧
      (((outNbhdSet D Z) ∩ groups j).card : ℝ) < (1 - η) * (groups j).card) with hBad
  set J := Finset.univ.filter (fun j => arcs i j) with hJ
  have hBj : ∀ j ∈ J, ((Bad j).card : ℝ) ≤ C * Real.exp (-L) := by
    intro j hj
    have hij : arcs i j := (Finset.mem_filter.mp hj).2
    have := bad_count D X (groups j) η ξ q hη0 hη1 hξ0 hξη hξh hq0 hq1 (hreg i j hij) L g m
      (hLX i) hg har1
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left har2 hCpos.le
  have hall : ((J.biUnion Bad).card : ℝ) < (X.powersetCard L).card := by
    rw [Finset.card_powersetCard]
    have h1 : ((J.biUnion Bad).card : ℝ) ≤ ∑ j ∈ J, ((Bad j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ j ∈ J, ((Bad j).card : ℝ) ≤ J.card * (C * Real.exp (-L)) := by
      have := Finset.sum_le_sum hBj
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hJr : (J.card : ℝ) ≤ r := by
      have : J.card ≤ r := (Finset.card_le_univ J).trans (by simp)
      exact_mod_cast this
    have h3 : (r : ℝ) * Real.exp (-L) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; exact hr
    have h4 : (J.card : ℝ) * (C * Real.exp (-L)) ≤ r * (C * Real.exp (-L)) :=
      mul_le_mul_of_nonneg_right hJr (by positivity)
    have h5 : (r : ℝ) * (C * Real.exp (-L)) < C := by
      calc (r : ℝ) * (C * Real.exp (-L)) = C * (r * Real.exp (-L)) := by ring
        _ < C * 1 := mul_lt_mul_of_pos_left h3 hCpos
        _ = C := mul_one _
    linarith
  have hall' : (J.biUnion Bad).card < (X.powersetCard L).card := by exact_mod_cast hall
  obtain ⟨A, hA, hAn⟩ := Finset.exists_mem_notMem_of_card_lt_card hall'
  obtain ⟨hAX, hAc⟩ := Finset.mem_powersetCard.mp hA
  refine ⟨A, hAX, hAc, ?_⟩
  intro j hij Z hZA hZc
  by_contra hcon
  push Not at hcon
  apply hAn
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
  rw [hBad, Finset.mem_filter]
  exact ⟨hA, Z, hZA, hZc, hcon⟩
end CSAux
theorem solution : ∀ η : ℝ, 0 < η → η < 1 →
    ∃ ξ K : ℝ, 0 < ξ ∧ ξ ≤ η ∧ 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) (r : ℕ)
      (groups : Fin r → Finset V) (arcs : Fin r → Fin r → Prop) (q : ℝ), 0 < q → q ≤ 1 →
      (∀ i j, arcs i j → AlmostKing.Query.IsLowerRegular D.Adj ξ q (groups i) (groups j)) →
      ∀ L : ℕ, K / q ≤ (L : ℝ) → (∀ i, L ≤ (groups i).card) → (r : ℝ) < Real.exp L →
      ∃ A : Fin r → Finset V, (∀ i, A i ⊆ groups i ∧ (A i).card = L) ∧
        ∀ i j, arcs i j → ∀ Z : Finset V, Z ⊆ A i → η * L ≤ (Z.card : ℝ) →
          (1 - η) * ((groups j).card : ℝ) ≤
            (((AlmostKing.Query.outNbhdSet D Z) ∩ groups j).card : ℝ) := by
  intro η hη0 hη1
  refine ⟨η / (2 * Real.exp 1) * Real.exp (-6 / η), (4 * Real.log (1 / η) + 2) / η, by positivity,
    ?_, ?_, ?_⟩
  · have h1 : Real.exp (-6 / η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < 6 / η := by positivity
      rw [neg_div]; linarith)
    have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have h2 : η / (2 * Real.exp 1) ≤ η := by
      apply div_le_self hη0.le; linarith
    calc η / (2 * Real.exp 1) * Real.exp (-6 / η) ≤ η / (2 * Real.exp 1) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ η := by rw [mul_one]; exact h2
  · have : 0 < Real.log (1 / η) :=
      Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hη0, hη1⟩)
    positivity
  · intro V _ _ D r groups arcs q hq0 hq1 hreg L hL hLX hr
    have h := fun i => CSAux.good_exists D r groups arcs η q hη0 hη1 hq0 hq1 hreg L hL hLX hr i
    choose A hA1 hA2 hA3 using h
    exact ⟨A, fun i => ⟨hA1 i, hA2 i⟩, fun i j hij Z hZ hZc => hA3 i j hij Z hZ hZc⟩
