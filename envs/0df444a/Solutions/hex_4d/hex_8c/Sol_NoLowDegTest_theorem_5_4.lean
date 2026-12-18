-- Prove2me | solution 1 for NoLowDegTest.theorem_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:46:47.773686+00:00
-- url     : https://prove2.me/submissions/33de9eff-684b-4708-93f6-ce7023d3b8e0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount
import Theorems.hex_de.hex_7f.Thm_NoLowDegTest_lemma_5_8
import Theorems.hex_17.hex_69.Thm_NoLowDegTest_fact_5_5
import Theorems.hex_48.hex_4a.Thm_NoLowDegTest_lemma_5_6
import Theorems.hex_16.hex_ec.Thm_NoLowDegTest_lemma_5_7

set_option autoImplicit false

open Matrix ComplexOrder
open NoLowDegTest

namespace T54

lemma rmCount_zero {q : ℕ} [hq : Fact q.Prime] (r : ℕ) : TwoFoldOPI.Supplement.rmCount q r 0 = 1 := by
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  unfold TwoFoldOPI.Supplement.rmCount
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero, Finset.mem_singleton,
    Finset.sum_eq_zero_iff, funext_iff, Pi.zero_apply, Fin.ext_iff, Fin.val_zero, true_implies,
    Finset.mem_univ]

lemma clD_empty {m q : ℕ} [hq : Fact q.Prime] (d : ℕ) : clD m q d (∅ : Set (Fin m → ZMod q)) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hmem : (monomial (fun _ => (⟨0, hq.out.pos⟩ : Fin q)) : (Fin m → ZMod q) → ZMod q) ∈
      polySpace m q d := by
    apply Submodule.subset_span
    refine ⟨⟨fun _ => ⟨0, hq.out.pos⟩, ?_⟩, rfl⟩
    simp
  have h1 := hx ⟨_, hmem⟩ (by
    simp only [vanIdeal, LinearMap.mem_ker]
    funext a; exact absurd a.2 (Set.notMem_empty _))
  simp [monomial] at h1


lemma cl_ncard_le {m q : ℕ} [hq : Fact q.Prime] (d r : ℕ) (A : Set (Fin m → ZMod q))
    (hA : A.ncard < TwoFoldOPI.Supplement.rmCount q r d) : (clD m q d A).ncard ≤ q ^ r := by
  by_cases hd : 1 ≤ d
  · apply lemma_5_8 d r hd
    rw [(lemma_5_7 d A).2, fact_5_5]
    haveI : Fintype (evalE m q d '' A) := Set.Finite.fintype (Set.Finite.image _ (Set.toFinite A))
    have h1 := finrank_span_le_card (R := ZMod q) (evalE m q d '' A)
    have h2 : (evalE m q d '' A).toFinset.card = (evalE m q d '' A).ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    have h3 := Set.ncard_image_le (f := evalE m q d) (s := A) (Set.toFinite A)
    omega
  · have hd0 : d = 0 := by omega
    subst hd0
    rw [rmCount_zero] at hA
    have hA0 : A.ncard = 0 := by omega
    have hAe : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).1 hA0
    rw [hAe, clD_empty]; simp

lemma bad_sub {m q : ℕ} [Fact q.Prime] (d t : ℕ) (v : Fin t → (Fin m → ZMod q))
    (h : ¬ LinearIndependent (ZMod q) (fun i => evalE m q d (v i))) :
    ∃ j : Fin t, v j ∈ clD m q d (Set.range (fun i : {i : Fin t // i ≠ j} => v i)) := by
  rw [linearIndependent_iff_notMem_span] at h
  push_neg at h
  obtain ⟨j, hj⟩ := h
  refine ⟨j, (lemma_5_6 d _ (v j)).2 ?_⟩
  have hset : (evalE m q d '' Set.range fun i : {i : Fin t // i ≠ j} => v i) =
      (fun i => evalE m q d (v i)) '' (Set.univ \ {j}) := by
    apply Set.ext; intro φ
    constructor
    · rintro ⟨y, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      exact ⟨i, ⟨Set.mem_univ _, hi⟩, rfl⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact ⟨v i, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
  rw [hset]; exact hj

open Classical in
lemma card_Bj {m q : ℕ} [hq : Fact q.Prime] (d r t : ℕ) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d)
    (j : Fin t) :
    (Finset.univ.filter (fun v : Fin t → (Fin m → ZMod q) =>
      v j ∈ clD m q d (Set.range (fun i : {i : Fin t // i ≠ j} => v i)))).card ≤
        (q ^ m) ^ (t - 1) * q ^ r := by
  classical
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp (Equiv.funSplitAt j (Fin m → ZMod q)).symm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hw : ∀ w : {i : Fin t // i ≠ j} → (Fin m → ZMod q),
      ∑ y : Fin m → ZMod q, (if ((Equiv.funSplitAt j (Fin m → ZMod q)).symm (y, w)) j ∈
        clD m q d (Set.range (fun i : {i : Fin t // i ≠ j} =>
          ((Equiv.funSplitAt j (Fin m → ZMod q)).symm (y, w)) i)) then 1 else 0) ≤ q ^ r := by
    intro w
    have e1 : ∀ y : Fin m → ZMod q, ((Equiv.funSplitAt j (Fin m → ZMod q)).symm (y, w)) j = y := by
      intro y; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    have e2 : ∀ y : Fin m → ZMod q, (fun i : {i : Fin t // i ≠ j} =>
        ((Equiv.funSplitAt j (Fin m → ZMod q)).symm (y, w)) i) = w := by
      intro y; funext i; simp [Equiv.funSplitAt, Equiv.piSplitAt, i.2]
    simp only [e1, e2]
    rw [← Finset.card_filter]
    have hS : (Finset.univ.filter (fun y => y ∈ clD m q d (Set.range w))).card =
        (clD m q d (Set.range w)).ncard := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext y; simp
    rw [hS]
    apply cl_ncard_le
    have h1 : (Set.range w).ncard ≤ Fintype.card {i : Fin t // i ≠ j} := by
      rw [← Set.image_univ]
      calc _ ≤ (Set.univ : Set {i : Fin t // i ≠ j}).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have h2 : Fintype.card {i : Fin t // i ≠ j} = t - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have h3 : 0 < t := Fin.pos j
    omega
  calc _ ≤ ∑ w : {i : Fin t // i ≠ j} → (Fin m → ZMod q), q ^ r := Finset.sum_le_sum (fun w _ => hw w)
    _ = (q ^ m) ^ (t - 1) * q ^ r := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

end T54

open Classical in
theorem solution {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ) (hd : d ≤ m * (q - 1))
    (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      ((Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
          LinearIndependent (ZMod q) (fun i => evalE m q d (v i))).card : ℝ) /
        (q : ℝ) ^ (m * t) := by
  set G := Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
    LinearIndependent (ZMod q) (fun i => evalE m q d (v i)) with hG
  set B := Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
    ¬ LinearIndependent (ZMod q) (fun i => evalE m q d (v i)) with hBdef
  have hGB : G.card + B.card = q ^ (m * t) := by
    rw [hG, hBdef, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have hB : B.card ≤ t * ((q ^ m) ^ (t - 1) * q ^ r) := by
    calc B.card ≤ (Finset.univ.biUnion fun j : Fin t => Finset.univ.filter (fun v : Fin t → (Fin m → ZMod q) =>
          v j ∈ clD m q d (Set.range (fun i : {i : Fin t // i ≠ j} => v i)))).card := by
          apply Finset.card_le_card
          intro v hv
          simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨j, hj⟩ := T54.bad_sub d t v hv
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨j, hj⟩
      _ ≤ ∑ j : Fin t, (Finset.univ.filter (fun v : Fin t → (Fin m → ZMod q) =>
          v j ∈ clD m q d (Set.range (fun i : {i : Fin t // i ≠ j} => v i)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin t, (q ^ m) ^ (t - 1) * q ^ r :=
          Finset.sum_le_sum (fun j _ => T54.card_Bj d r t ht j)
      _ = t * ((q ^ m) ^ (t - 1) * q ^ r) := by simp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hGB' : (G.card : ℝ) = (q : ℝ) ^ (m * t) - B.card := by
    have : ((G.card + B.card : ℕ) : ℝ) = ((q ^ (m * t) : ℕ) : ℝ) := by rw [hGB]
    push_cast at this; linarith
  have hB' : (B.card : ℝ) ≤ t * (((q : ℝ) ^ m) ^ (t - 1) * (q : ℝ) ^ r) := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0
    have hB0 : (B.card : ℝ) = 0 := by
      have : (B.card : ℝ) ≤ 0 := by simpa using hB'
      have h2 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      linarith
    rw [hGB', hB0]; simp
  · rw [le_div_iff₀ (by positivity), hGB']
    have hz : (q : ℝ) ^ ((r : ℤ) - m) = (q : ℝ) ^ r / (q : ℝ) ^ m := by
      rw [zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast]
    have hmt : (q : ℝ) ^ (m * t) = (q : ℝ) ^ m * ((q : ℝ) ^ m) ^ (t - 1) := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel htpos]
    rw [hz, hmt]
    have hqm : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    have key : (t : ℝ) * ((q : ℝ) ^ r / (q : ℝ) ^ m) * ((q : ℝ) ^ m * ((q : ℝ) ^ m) ^ (t - 1)) =
        t * (((q : ℝ) ^ m) ^ (t - 1) * (q : ℝ) ^ r) := by
      field_simp
    nlinarith [key, hB']
