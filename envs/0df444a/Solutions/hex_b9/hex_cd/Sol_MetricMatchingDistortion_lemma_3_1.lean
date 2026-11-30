-- Prove2me | solution 1 for MetricMatchingDistortion.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:17.565752+00:00
-- url     : https://prove2.me/submissions/aa716357-5ea1-44f9-b4b5-57eda77c4a95

import Mathlib
import Definitions.hex_db.hex_02.Def_MetricMatchingDistortion_IsClusterCompletion

open MetricMatchingDistortion

namespace MMD_L31

open Finset

section Flow

lemma transGen_path {V : Type*} {r : V → V → Prop} {a b : V} (h : Relation.TransGen r a b) :
    ∃ m, 0 < m ∧ ∃ p : ℕ → V, p 0 = a ∧ p m = b ∧ ∀ i < m, r (p i) (p (i + 1)) := by
  induction h with
  | @single c hac =>
    refine ⟨1, one_pos, fun i => if i = 0 then a else c, by simp, by simp, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    simpa using hac
  | @tail b c _ hbc ih =>
    obtain ⟨m, hm, p, h0, hpm, hr⟩ := ih
    refine ⟨m + 1, by omega, fun i => if i ≤ m then p i else c, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases h : i + 1 ≤ m
    · simp only [h, show i ≤ m by omega, if_true]
      exact hr i (by omega)
    · have : i = m := by omega
      subst this
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hpm]
      exact hbc

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cycle_cancel (G : V → V → ℝ) (hG : ∀ i j, 0 ≤ G i j) {m : ℕ} (hm : 0 < m) (p : ℕ → V)
    (hp0 : p m = p 0) (hpos : ∀ i < m, 0 < G (p i) (p (i + 1))) :
    ∃ G' : V → V → ℝ, (∀ i j, 0 ≤ G' i j) ∧ (∀ i j, G' i j ≤ G i j) ∧
      (∀ j, ∑ i, G' i j - ∑ l, G' j l = ∑ i, G i j - ∑ l, G j l) ∧
      ∑ i, ∑ j, G' i j < ∑ i, ∑ j, G i j := by
  set h : V → V → ℝ := fun u v =>
    ∑ i ∈ range m, if p i = u ∧ p (i + 1) = v then (1 : ℝ) else 0 with hdef
  have hne : (range m).Nonempty := ⟨0, by simp [hm]⟩
  set μ := (range m).inf' hne (fun i => G (p i) (p (i + 1))) with hμdef
  have hμ : 0 < μ := by
    rw [hμdef, Finset.lt_inf'_iff]
    intro i hi
    exact hpos i (by simpa using hi)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set ε := μ / m with hεdef
  have hε : 0 < ε := div_pos hμ hmR
  have hh0 : ∀ u v, 0 ≤ h u v := fun u v => sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hhm : ∀ u v, h u v ≤ m := fun u v => by
    calc h u v ≤ ∑ i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = m := by simp
  have hle : ∀ u v, ε * h u v ≤ G u v := by
    intro u v
    by_cases hz : h u v = 0
    · rw [hz, mul_zero]; exact hG u v
    · obtain ⟨i, hi, hiu⟩ : ∃ i ∈ range m, p i = u ∧ p (i + 1) = v := by
        by_contra hcon
        apply hz
        apply sum_eq_zero
        intro i hi
        rw [if_neg]
        exact fun hh => hcon ⟨i, hi, hh⟩
      have h1 : μ ≤ G u v := by
        rw [← hiu.1, ← hiu.2]
        exact inf'_le _ hi
      calc ε * h u v ≤ ε * m := mul_le_mul_of_nonneg_left (hhm u v) hε.le
        _ = μ := by rw [hεdef]; field_simp
        _ ≤ G u v := h1
  have hout : ∀ u, ∑ v, h u v = ∑ i ∈ range m, if p i = u then (1 : ℝ) else 0 := by
    intro u
    simp only [hdef]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hu : p i = u
    · simp [hu]
    · simp [hu]
  have hin : ∀ v, ∑ u, h u v = ∑ i ∈ range m, if p (i + 1) = v then (1 : ℝ) else 0 := by
    intro v
    simp only [hdef]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hv : p (i + 1) = v
    · simp [hv]
    · simp [hv]
  have hshift : ∀ v, (∑ i ∈ range m, if p (i + 1) = v then (1 : ℝ) else 0) =
      ∑ i ∈ range m, if p i = v then (1 : ℝ) else 0 := by
    intro v
    have h1 := Finset.sum_range_succ (fun i => if p i = v then (1 : ℝ) else 0) m
    have h2 := Finset.sum_range_succ' (fun i => if p i = v then (1 : ℝ) else 0) m
    simp only [hp0] at h1
    linarith
  have htot : ∑ u, ∑ v, h u v = m := by
    simp_rw [hout]
    rw [sum_comm]
    simp
  refine ⟨fun u v => G u v - ε * h u v, ?_, ?_, ?_, ?_⟩
  · intro u v; linarith [hle u v]
  · intro u v; nlinarith [hh0 u v]
  · intro j
    simp only [sum_sub_distrib, ← mul_sum]
    rw [hin j, hout j, hshift j]
    ring
  · simp only [sum_sub_distrib, ← mul_sum]
    rw [htot]
    nlinarith

lemma acyclic_subflow (F : V → V → ℝ) (U W : V → ℝ) (hF : ∀ i j, 0 ≤ F i j) (hU : ∀ j, 0 ≤ U j)
    (hW : ∀ j, 0 ≤ W j) (hbal : ∀ j, U j + ∑ i, F i j = W j + ∑ l, F j l) :
    ∃ G : V → V → ℝ, (∀ i j, 0 ≤ G i j) ∧ (∀ i j, G i j ≤ F i j) ∧
      (∀ j, U j + ∑ i, G i j = W j + ∑ l, G j l) ∧ ∀ j, U j + ∑ i, G i j ≤ ∑ i, U i := by
  set S : Set (V → V → ℝ) := {G | (∀ i j, 0 ≤ G i j) ∧ (∀ i j, G i j ≤ F i j) ∧
    ∀ j, U j + ∑ i, G i j = W j + ∑ l, G j l} with hSdef
  have hSc : IsCompact S := by
    apply (isCompact_Icc (a := (0 : V → V → ℝ)) (b := F)).of_isClosed_subset
    · have : S = (⋂ i, ⋂ j, {G : V → V → ℝ | 0 ≤ G i j}) ∩ (⋂ i, ⋂ j, {G | G i j ≤ F i j}) ∩
          ⋂ j, {G | U j + ∑ i, G i j = W j + ∑ l, G j l} := by
        ext G; simp [S, and_assoc]
      rw [this]
      refine ((isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
        (isClosed_iInter fun i => isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun j => ?_)
      · exact isClosed_le continuous_const (by fun_prop)
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro G hG
      exact ⟨fun i j => hG.1 i j, fun i j => hG.2.1 i j⟩
  have hSne : S.Nonempty := ⟨F, hF, fun i j => le_rfl, hbal⟩
  obtain ⟨G, hGS, hGmin⟩ := hSc.exists_isMinOn hSne
    (f := fun G => ∑ i, ∑ j, G i j) (by fun_prop : Continuous fun G : V → V → ℝ => ∑ i, ∑ j, G i j).continuousOn
  obtain ⟨hG0, hGF, hGbal⟩ := hGS
  have hacyc : ∀ j, ¬ Relation.TransGen (fun a b => 0 < G a b) j j := by
    intro j hj
    obtain ⟨m, hm, p, hp0, hpm, hr⟩ := transGen_path hj
    obtain ⟨G', h0, hle, hdeg, hlt⟩ := cycle_cancel G hG0 hm p (by rw [hpm, hp0]) hr
    have hG'S : G' ∈ S := ⟨h0, fun i j => (hle i j).trans (hGF i j), fun l => by
      have := hdeg l; have := hGbal l; linarith⟩
    have := isMinOn_iff.1 hGmin G' hG'S
    linarith
  refine ⟨G, hG0, hGF, hGbal, fun j => ?_⟩
  classical
  set C := univ.filter (fun i => Relation.TransGen (fun a b => 0 < G a b) i j) with hCdef
  have hjC : j ∉ C := by simp [C, hacyc j]
  have henter : ∀ l i, i ∈ C → l ∉ C → G l i = 0 := by
    intro l i hi hl
    by_contra hne
    have hpos : 0 < G l i := lt_of_le_of_ne (hG0 l i) (Ne.symm hne)
    apply hl
    simp only [C, mem_filter, mem_univ, true_and] at hi ⊢
    exact Relation.TransGen.head hpos hi
  have hinto : ∀ i, i ∉ C → G i j = 0 := by
    intro i hi
    by_contra hne
    apply hi
    simp only [C, mem_filter, mem_univ, true_and]
    exact Relation.TransGen.single (lt_of_le_of_ne (hG0 i j) (Ne.symm hne))
  have e1 : ∀ i, ∑ l, G l i = ∑ l ∈ C, G l i + ∑ l ∈ Cᶜ, G l i :=
    fun i => (sum_add_sum_compl C _).symm
  have e3 : ∀ i, ∑ l, G i l = ∑ l ∈ C, G i l + ∑ l ∈ Cᶜ, G i l :=
    fun i => (sum_add_sum_compl C _).symm
  have h1 : ∑ i ∈ C, (U i + ∑ l, G l i) = ∑ i ∈ C, U i + ∑ i ∈ C, ∑ l ∈ C, G l i := by
    rw [sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [e1 i, sum_eq_zero (s := Cᶜ) (fun l hl => henter l i hi (by simpa using hl)), add_zero]
  have h2 : ∑ i ∈ C, (W i + ∑ l, G i l) =
      ∑ i ∈ C, W i + (∑ i ∈ C, ∑ l ∈ C, G i l + ∑ i ∈ C, ∑ l ∈ Cᶜ, G i l) := by
    rw [sum_add_distrib, ← sum_add_distrib (s := C) (f := fun i => ∑ l ∈ C, G i l)]
    congr 1
    exact sum_congr rfl fun i _ => e3 i
  have h3 : ∑ i ∈ C, ∑ l ∈ C, G l i = ∑ i ∈ C, ∑ l ∈ C, G i l := sum_comm
  have h4 : ∑ i ∈ C, (U i + ∑ l, G l i) = ∑ i ∈ C, (W i + ∑ l, G i l) :=
    sum_congr rfl fun i _ => hGbal i
  have hWC : 0 ≤ ∑ i ∈ C, W i := sum_nonneg fun i _ => hW i
  have hinj : ∑ i, G i j ≤ ∑ i ∈ C, ∑ l ∈ Cᶜ, G i l := by
    rw [← sum_add_sum_compl C (fun i => G i j),
      sum_eq_zero (s := Cᶜ) (fun i hi => hinto i (by simpa using hi)), add_zero]
    exact sum_le_sum fun i _ => single_le_sum (f := fun l => G i l) (fun l _ => hG0 i l)
      (by simpa using hjC)
  have hUj : U j + ∑ i ∈ C, U i ≤ ∑ i, U i := by
    rw [← sum_insert hjC]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hU i
  linarith

end Flow

section Completion

variable {n : ℕ}

lemma le_clusterWeight (c : Fin n ⊕ Fin n → Fin n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (a b j : Fin n) (ha : c (Sum.inl a) = j) (hb : c (Sum.inr b) = j) :
    d (Sum.inl a) (Sum.inr b) ≤ clusterWeight c d j := by
  unfold clusterWeight
  rw [Finset.le_fold_max]
  right
  exact ⟨(a, b), by simp [ha, hb], le_rfl⟩

lemma clusterWeight_nonneg (c : Fin n ⊕ Fin n → Fin n) (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (j : Fin n) : 0 ≤ clusterWeight c d j := by
  unfold clusterWeight
  rw [Finset.le_fold_max]
  left
  exact le_rfl


lemma exists_completion (X : Fin n → Fin n → ℝ) (c : Fin n ⊕ Fin n → Fin n)
    (hX : IsPartialFractionalMatching X) (hc : IsBalanced c) :
    ∃ M, IsPerfectFractionalMatching M ∧ ∀ d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ,
      (∀ a b, 0 ≤ d (Sum.inl a) (Sum.inr b)) →
        fracCost M d ≤ fracCost X d + ∑ j, min (unmatchedMass X) ((clusterAgents c j).card : ℝ) *
          clusterWeight c d j := by
  classical
  obtain ⟨hX0, hXr, hXc⟩ := hX
  -- deficits
  set u : Fin n → ℝ := fun a => 1 - ∑ b, X a b with hudef
  set v : Fin n → ℝ := fun b => 1 - ∑ a, X a b with hvdef
  have hu : ∀ a, 0 ≤ u a := fun a => by simp only [hudef]; linarith [hXr a]
  have hv : ∀ b, 0 ≤ v b := fun b => by simp only [hvdef]; linarith [hXc b]
  -- cluster graph
  set F : Fin n → Fin n → ℝ := fun i j => ∑ a, ∑ b,
    if c (Sum.inr b) = i ∧ c (Sum.inl a) = j ∧ i ≠ j then X a b else 0 with hFdef
  set U : Fin n → ℝ := fun j => ∑ a, if c (Sum.inl a) = j then u a else 0 with hUdef
  set V : Fin n → ℝ := fun j => ∑ b, if c (Sum.inr b) = j then v b else 0 with hVdef
  have hF0 : ∀ i j, 0 ≤ F i j := fun i j =>
    sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> simp [hX0 a b]
  have hU0 : ∀ j, 0 ≤ U j := fun j => sum_nonneg fun a _ => by split_ifs <;> simp [hu a]
  have hV0 : ∀ j, 0 ≤ V j := fun j => sum_nonneg fun b _ => by split_ifs <;> simp [hv b]
  have hFin : ∀ j, ∑ i, F i j =
      ∑ a, ∑ b, if c (Sum.inl a) = j ∧ c (Sum.inr b) ≠ j then X a b else 0 := by
    intro j
    simp only [hFdef]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single (c (Sum.inr b))]
    · by_cases h1 : c (Sum.inl a) = j <;> by_cases h2 : c (Sum.inr b) = j <;> simp [h1, h2]
    · intro i _ hi
      rw [if_neg]
      exact fun h => hi h.1.symm
    · simp
  have hFout : ∀ j, ∑ l, F j l =
      ∑ a, ∑ b, if c (Sum.inr b) = j ∧ c (Sum.inl a) ≠ j then X a b else 0 := by
    intro j
    simp only [hFdef]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single (c (Sum.inl a))]
    · by_cases h1 : c (Sum.inl a) = j <;> by_cases h2 : c (Sum.inr b) = j <;>
        (try simp [h1, h2, eq_comm]) <;> (try (intro h; exact absurd h.symm h1))
    · intro l _ hl
      rw [if_neg]
      exact fun h => hl h.2.1.symm
    · simp
  have hbal : ∀ j, U j + ∑ i, F i j = V j + ∑ l, F j l := by
    intro j
    have hcard : ((univ.filter fun a => c (Sum.inl a) = j).card : ℝ) =
        ((univ.filter fun b => c (Sum.inr b) = j).card : ℝ) := by exact_mod_cast hc j
    rw [natCast_card_filter, natCast_card_filter] at hcard
    have hU' : U j = ∑ a, (if c (Sum.inl a) = j then (1 : ℝ) else 0) -
        ∑ a, ∑ b, (if c (Sum.inl a) = j then X a b else 0) := by
      simp only [hUdef, hudef]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    have hV' : V j = ∑ b, (if c (Sum.inr b) = j then (1 : ℝ) else 0) -
        ∑ a, ∑ b, (if c (Sum.inr b) = j then X a b else 0) := by
      simp only [hVdef, hvdef]
      rw [sum_comm (f := fun a b => if c (Sum.inr b) = j then X a b else 0), ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    have hpt : ∑ a, ∑ b, (if c (Sum.inl a) = j then X a b else 0) -
        ∑ a, ∑ b, (if c (Sum.inl a) = j ∧ c (Sum.inr b) ≠ j then X a b else 0) =
        ∑ a, ∑ b, (if c (Sum.inr b) = j then X a b else 0) -
        ∑ a, ∑ b, (if c (Sum.inr b) = j ∧ c (Sum.inl a) ≠ j then X a b else 0) := by
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h1 : c (Sum.inl a) = j <;> by_cases h2 : c (Sum.inr b) = j <;> simp [h1, h2]
    rw [hFin, hFout, hU', hV']
    linarith
  obtain ⟨G, hG0, hGF, hGbal, hGk⟩ := MMD_L31.acyclic_subflow F U V hF0 hU0 hV0 hbal
  have hUk : ∑ i, U i = unmatchedMass X := by
    simp only [hUdef, hudef, unmatchedMass]
    rw [sum_comm]
    simp [Finset.sum_sub_distrib]
  -- proportional removal
  set ρ : Fin n → Fin n → ℝ := fun i j => G i j / F i j with hρdef
  have hρ0 : ∀ i j, 0 ≤ ρ i j := fun i j => div_nonneg (hG0 i j) (hF0 i j)
  have hρ1 : ∀ i j, ρ i j ≤ 1 := fun i j => div_le_one_of_le₀ (hGF i j) (hF0 i j)
  have hρF : ∀ i j, ρ i j * F i j = G i j := by
    intro i j
    by_cases hF : F i j = 0
    · have : G i j = 0 := le_antisymm (hF ▸ hGF i j) (hG0 i j)
      simp [hρdef, hF, this]
    · simp only [hρdef]; field_simp
  set R : Fin n → Fin n → ℝ := fun a b =>
    if c (Sum.inl a) ≠ c (Sum.inr b) then X a b * ρ (c (Sum.inr b)) (c (Sum.inl a)) else 0
    with hRdef
  have hR0 : ∀ a b, 0 ≤ R a b := fun a b => by
    simp only [hRdef]; split_ifs
    · exact mul_nonneg (hX0 a b) (hρ0 _ _)
    · exact le_rfl
  have hRX : ∀ a b, R a b ≤ X a b := fun a b => by
    simp only [hRdef]; split_ifs
    · exact mul_le_of_le_one_right (hX0 a b) (hρ1 _ _)
    · exact hX0 a b
  have hRin : ∀ j, ∑ a, (if c (Sum.inl a) = j then ∑ b, R a b else 0) = ∑ i, G i j := by
    intro j
    symm
    calc ∑ i, G i j = ∑ i, ρ i j * F i j := sum_congr rfl fun i _ => (hρF i j).symm
      _ = ∑ a, ∑ b, ∑ i, ρ i j *
            (if c (Sum.inr b) = i ∧ c (Sum.inl a) = j ∧ i ≠ j then X a b else 0) := by
          simp only [hFdef, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
      _ = ∑ a, ∑ b, if c (Sum.inl a) = j ∧ c (Sum.inr b) ≠ j then
            X a b * ρ (c (Sum.inr b)) j else 0 := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [sum_eq_single (c (Sum.inr b))]
          · by_cases h1 : c (Sum.inl a) = j <;> by_cases h2 : c (Sum.inr b) = j <;>
              simp [h1, h2, mul_comm]
          · intro i _ hi
            rw [if_neg (fun h => hi h.1.symm), mul_zero]
          · simp
      _ = ∑ a, (if c (Sum.inl a) = j then ∑ b, R a b else 0) := by
          refine sum_congr rfl fun a _ => ?_
          by_cases h : c (Sum.inl a) = j
          · simp only [h, if_true, true_and, hRdef]
            refine sum_congr rfl fun b _ => ?_
            by_cases h2 : c (Sum.inr b) = j
            · simp [h2]
            · simp [h2, Ne.symm h2]
          · simp [h]
  have hRout : ∀ j, ∑ b, (if c (Sum.inr b) = j then ∑ a, R a b else 0) = ∑ l, G j l := by
    intro j
    symm
    calc ∑ l, G j l = ∑ l, ρ j l * F j l := sum_congr rfl fun l _ => (hρF j l).symm
      _ = ∑ a, ∑ b, ∑ l, ρ j l *
            (if c (Sum.inr b) = j ∧ c (Sum.inl a) = l ∧ j ≠ l then X a b else 0) := by
          simp only [hFdef, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
      _ = ∑ a, ∑ b, if c (Sum.inr b) = j ∧ c (Sum.inl a) ≠ j then
            X a b * ρ j (c (Sum.inl a)) else 0 := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [sum_eq_single (c (Sum.inl a))]
          · by_cases h1 : c (Sum.inl a) = j <;> by_cases h2 : c (Sum.inr b) = j <;>
              (try simp [h1, h2, mul_comm, eq_comm]) <;> (try (intro h; exact absurd h.symm h1))
          · intro l _ hl
            rw [if_neg (fun h => hl h.2.1.symm), mul_zero]
          · simp
      _ = ∑ b, (if c (Sum.inr b) = j then ∑ a, R a b else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          by_cases h : c (Sum.inr b) = j
          · simp only [h, if_true, true_and, hRdef]
            try (refine sum_congr rfl fun a _ => ?_; by_cases h2 : c (Sum.inl a) = j <;> simp [h2])
          · simp [h]
  -- new deficits
  set α : Fin n → ℝ := fun a => u a + ∑ b, R a b with hαdef
  set β : Fin n → ℝ := fun b => v b + ∑ a, R a b with hβdef
  set φ : Fin n → ℝ := fun j => ∑ a, if c (Sum.inl a) = j then α a else 0 with hφdef
  have hα0 : ∀ a, 0 ≤ α a := fun a => add_nonneg (hu a) (sum_nonneg fun b _ => hR0 a b)
  have hβ0 : ∀ b, 0 ≤ β b := fun b => add_nonneg (hv b) (sum_nonneg fun a _ => hR0 a b)
  have hα1 : ∀ a, α a ≤ 1 := fun a => by
    have := sum_le_sum fun b (_ : b ∈ univ) => hRX a b
    simp only [hαdef, hudef]; linarith
  have hφU : ∀ j, φ j = U j + ∑ i, G i j := by
    intro j
    rw [← hRin j]
    simp only [hφdef, hUdef, hαdef, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have hψ : ∀ j, ∑ b, (if c (Sum.inr b) = j then β b else 0) = φ j := by
    intro j
    rw [hφU, hGbal j, ← hRout j]
    simp only [hVdef, hβdef, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hφ0 : ∀ j, 0 ≤ φ j := fun j => sum_nonneg fun a _ => by split_ifs <;> simp [hα0 a]
  have hαφ : ∀ a, α a ≤ φ (c (Sum.inl a)) := by
    intro a
    have := single_le_sum (f := fun a' => if c (Sum.inl a') = c (Sum.inl a) then α a' else 0)
      (fun i _ => by split_ifs <;> simp [hα0 i]) (mem_univ a)
    simpa [hφdef] using this
  have hβφ : ∀ b, β b ≤ φ (c (Sum.inr b)) := by
    intro b
    have := single_le_sum (f := fun b' => if c (Sum.inr b') = c (Sum.inr b) then β b' else 0)
      (fun i _ => by split_ifs <;> simp [hβ0 i]) (mem_univ b)
    rw [← hψ]
    simpa using this
  -- new mass
  set N : Fin n → Fin n → ℝ := fun a b =>
    if c (Sum.inl a) = c (Sum.inr b) then α a * β b / φ (c (Sum.inl a)) else 0 with hNdef
  have hN0 : ∀ a b, 0 ≤ N a b := fun a b => by
    simp only [hNdef]; split_ifs
    · exact div_nonneg (mul_nonneg (hα0 a) (hβ0 b)) (hφ0 _)
    · exact le_rfl
  have hNrow : ∀ a, ∑ b, N a b = α a := by
    intro a
    by_cases hz : φ (c (Sum.inl a)) = 0
    · have : α a = 0 := le_antisymm (hz ▸ hαφ a) (hα0 a)
      rw [this]
      exact sum_eq_zero fun b _ => by simp [hNdef, hz]
    · calc ∑ b, N a b = ∑ b, α a / φ (c (Sum.inl a)) *
            (if c (Sum.inr b) = c (Sum.inl a) then β b else 0) := by
            refine sum_congr rfl fun b _ => ?_
            simp only [hNdef]
            by_cases h : c (Sum.inl a) = c (Sum.inr b)
            · rw [if_pos h, if_pos h.symm]; ring
            · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
        _ = α a := by rw [← mul_sum, hψ]; field_simp
  have hNcol : ∀ b, ∑ a, N a b = β b := by
    intro b
    by_cases hz : φ (c (Sum.inr b)) = 0
    · have : β b = 0 := le_antisymm (hz ▸ hβφ b) (hβ0 b)
      rw [this]
      refine sum_eq_zero fun a _ => ?_
      simp only [hNdef]
      split_ifs with h
      · rw [h, hz, div_zero]
      · rfl
    · calc ∑ a, N a b = ∑ a, β b / φ (c (Sum.inr b)) *
            (if c (Sum.inl a) = c (Sum.inr b) then α a else 0) := by
            refine sum_congr rfl fun a _ => ?_
            simp only [hNdef]
            by_cases h : c (Sum.inl a) = c (Sum.inr b)
            · rw [if_pos h, if_pos h, h]; ring
            · rw [if_neg h, if_neg h, mul_zero]
        _ = β b := by
            rw [← mul_sum]
            have : ∑ a, (if c (Sum.inl a) = c (Sum.inr b) then α a else 0) = φ (c (Sum.inr b)) :=
              rfl
            rw [this]; field_simp
  refine ⟨fun a b => X a b - R a b + N a b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    have := hRX a b; have := hN0 a b
    linarith
  · intro a
    rw [sum_add_distrib, sum_sub_distrib, hNrow]
    simp only [hαdef, hudef]
    ring
  · intro b
    rw [sum_add_distrib, sum_sub_distrib, hNcol]
    simp only [hβdef, hvdef]
    ring
  · intro d hd
    set w : Fin n → ℝ := fun j => clusterWeight c d j with hwdef
    have hcost : fracCost (fun a b => X a b - R a b + N a b) d =
        fracCost X d - ∑ a, ∑ b, R a b * d (Sum.inl a) (Sum.inr b) +
          ∑ a, ∑ b, N a b * d (Sum.inl a) (Sum.inr b) := by
      simp only [fracCost, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have hRd : 0 ≤ ∑ a, ∑ b, R a b * d (Sum.inl a) (Sum.inr b) :=
      sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hR0 a b) (hd a b)
    have hNd : ∑ a, ∑ b, N a b * d (Sum.inl a) (Sum.inr b) ≤
        ∑ a, ∑ b, N a b * w (c (Sum.inl a)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases h : c (Sum.inl a) = c (Sum.inr b)
      · exact mul_le_mul_of_nonneg_left
          (le_clusterWeight c d a b (c (Sum.inl a)) rfl h.symm) (hN0 a b)
      · simp [hNdef, h]
    have hNw : ∑ a, ∑ b, N a b * w (c (Sum.inl a)) = ∑ j, φ j * w j := by
      calc ∑ a, ∑ b, N a b * w (c (Sum.inl a)) = ∑ a, α a * w (c (Sum.inl a)) :=
            sum_congr rfl fun a _ => by rw [← sum_mul, hNrow]
        _ = ∑ j, φ j * w j := by
            simp only [hφdef, sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun a _ => ?_
            simp [ite_mul]
    have hφw : ∑ j, φ j * w j ≤
        ∑ j, min (unmatchedMass X) ((clusterAgents c j).card : ℝ) * clusterWeight c d j := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (clusterWeight_nonneg c d j)
      refine le_min ?_ ?_
      · rw [hφU, ← hUk]; exact hGk j
      · unfold clusterAgents
        rw [natCast_card_filter]
        exact sum_le_sum fun a _ => by split_ifs <;> simp [hα1 a]
    rw [hcost]
    linarith

end Completion

end MMD_L31

open MMD_L31 in
theorem solution (n : ℕ) [NeZero n] :
    ∃ complete : (Fin n → Fin n → ℝ) → (Fin n ⊕ Fin n → Fin n) → (Fin n → Fin n → ℝ),
      IsClusterCompletion complete := by
  classical
  refine ⟨fun X c => if h : ∃ M, IsPerfectFractionalMatching M ∧
      ∀ d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ, (∀ a b, 0 ≤ d (Sum.inl a) (Sum.inr b)) →
        fracCost M d ≤ fracCost X d + ∑ j, min (unmatchedMass X) ((clusterAgents c j).card : ℝ) *
          clusterWeight c d j then h.choose else X, ?_⟩
  intro X c hX hc
  have hex := exists_completion X c hX hc
  simp only [dif_pos hex]
  refine ⟨hex.choose_spec.1, fun d hd => ⟨hex.choose_spec.2 d hd, ?_⟩⟩
  unfold partitionCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (min_le_left _ _)
    (clusterWeight_nonneg c d j)
