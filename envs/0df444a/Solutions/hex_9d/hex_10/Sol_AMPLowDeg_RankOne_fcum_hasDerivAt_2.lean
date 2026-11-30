-- Prove2me | solution 2 for AMPLowDeg.RankOne.fcum_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:12:24.723427+00:00
-- url     : https://prove2.me/submissions/75172918-704b-4bec-b1d4-c4630b336888

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FB
open AMPLowDeg.RankOne

theorem avoid_parts_of_mem {ι : Type*} [DecidableEq ι] {U D : Finset ι}
    (P : Finpartition U) (hD : D ∈ P.parts) : (P.avoid D).parts = P.parts.erase D := by
  ext c
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨d, hd, hdD, rfl⟩
    have hne : d ≠ D := by rintro rfl; exact hdD le_rfl
    have hdis : Disjoint d D := P.disjoint hd hD hne
    rw [Finset.sdiff_eq_self_of_disjoint hdis]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, hc⟩
    have hdis : Disjoint c D := P.disjoint hc hD hne
    refine ⟨c, hc, ?_, Finset.sdiff_eq_self_of_disjoint hdis⟩
    intro hle
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hc
    exact Finset.disjoint_left.1 hdis hx (hle hx)

/-- Fixed-block bijection: partitions of `U` containing the block `D` ↔ partitions of `U \ D`. -/
theorem block_fixed {ι : Type*} [DecidableEq ι] (U D : Finset ι) (hDU : D ⊆ U) (hD : D.Nonempty)
    (G : Finset (Finset ι) → ℝ) :
    ∑ P : Finpartition U, (if D ∈ P.parts then G (P.parts.erase D) else 0) =
      ∑ Q : Finpartition (U \ D), G Q.parts := by
  rw [← Finset.sum_filter]
  have hc : U \ D ⊔ D = U := Finset.sdiff_union_of_subset hDU
  have hdis : Disjoint (U \ D) D := Finset.sdiff_disjoint
  refine Finset.sum_bij' (fun P _ => P.avoid D)
    (fun Q _ => Q.extend (b := D) hD.ne_empty hdis hc) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro Q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finpartition.extend_parts]
    exact Finset.mem_insert_self _ _
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    ext1
    rw [Finpartition.extend_parts, avoid_parts_of_mem P hP, Finset.insert_erase hP]
  · intro Q _
    have hDQ : D ∉ Q.parts := by
      intro h
      obtain ⟨x, hx⟩ := hD
      have := Q.le h hx
      exact (Finset.mem_sdiff.1 this).2 hx
    ext1
    rw [avoid_parts_of_mem _ (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _),
      Finpartition.extend_parts, Finset.erase_insert hDQ]
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rw [avoid_parts_of_mem P hP]

/-- Block lemma. -/
theorem block_sum {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (G : Finset ι → Finset (Finset ι) → ℝ) :
    ∑ P : Finpartition U, ∑ D ∈ P.parts, G D (P.parts.erase D) =
      ∑ D ∈ U.powerset.filter (fun D => D.Nonempty), ∑ Q : Finpartition (U \ D), G D Q.parts := by
  have h1 : ∀ P : Finpartition U, ∑ D ∈ P.parts, G D (P.parts.erase D) =
      ∑ D ∈ U.powerset.filter (fun D => D.Nonempty),
        (if D ∈ P.parts then G D (P.parts.erase D) else 0) := by
    intro P
    rw [← Finset.sum_filter]
    congr 1
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h; exact ⟨⟨P.le h, P.nonempty_of_mem_parts h⟩, h⟩
    · intro h; exact h.2
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro D hD
  simp only [Finset.mem_filter, Finset.mem_powerset] at hD
  exact block_fixed U D hD.1 hD.2 (G D)

theorem cumCoeff_succ_of_pos {k : ℕ} (hk : 1 ≤ k) :
    cumCoeff (k + 1) = -(k : ℝ) * cumCoeff k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [cumCoeff, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  ring

theorem cumCoeff_add_pred {k : ℕ} (hk : 1 ≤ k) :
    cumCoeff k + ((k - 1 : ℕ) : ℝ) * cumCoeff (k - 1) = if k = 1 then 1 else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [cumCoeff]
  · rw [if_neg (by omega), Nat.add_sub_cancel, cumCoeff_succ_of_pos hj]
    ring

theorem split_insert {ι : Type*} [DecidableEq ι] (a : ι) (S : Finset ι) (ha : a ∉ S)
    (F : Finset ι → ℝ) :
    ∑ D ∈ (insert a S).powerset.filter (fun D => D.Nonempty), F D =
      ∑ D ∈ S.powerset.filter (fun D => D.Nonempty), F D + ∑ J ∈ S.powerset, F (insert a J) := by
  rw [Finset.powerset_insert, Finset.filter_union, Finset.sum_union]
  · congr 1
    rw [Finset.filter_true_of_mem (fun D hD => by
      obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hD
      exact Finset.insert_nonempty _ _)]
    rw [Finset.sum_image]
    intro J₁ h₁ J₂ h₂ h
    have h₁' : a ∉ J₁ := fun h' => ha (Finset.mem_powerset.1 h₁ h')
    have h₂' : a ∉ J₂ := fun h' => ha (Finset.mem_powerset.1 h₂ h')
    have := congrArg (fun T => T.erase a) h
    simpa [Finset.erase_insert h₁', Finset.erase_insert h₂'] using this
  · rw [Finset.disjoint_left]
    intro D h1 h2
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at h1 h2
    obtain ⟨⟨J, -, rfl⟩, -⟩ := h2
    exact ha (h1.1 (Finset.mem_insert_self _ _))

theorem parts_eq_singleton_of_card {ι : Type*} [DecidableEq ι] {U : Finset ι}
    (P : Finpartition U) (h : P.parts.card = 1) : P.parts = {U} := by
  obtain ⟨B, hB⟩ := Finset.card_eq_one.1 h
  have := P.sup_parts
  rw [hB, Finset.sup_singleton] at this
  rw [hB, show B = U from this]

theorem sum_one_part {ι : Type*} [DecidableEq ι] (U : Finset ι) (hU : U.Nonempty)
    (m : Finset ι → ℝ) :
    ∑ P : Finpartition U, (cumCoeff P.parts.card +
        ((P.parts.card - 1 : ℕ) : ℝ) * cumCoeff (P.parts.card - 1)) * ∏ A ∈ P.parts, m A = m U := by
  rw [Finset.sum_eq_single (Finpartition.indiscrete hU.ne_empty)]
  · simp [Finpartition.indiscrete_parts, cumCoeff]
  · intro P _ hP
    have h1 : 1 ≤ P.parts.card :=
      Finset.card_pos.2 (P.parts_nonempty hU.ne_empty)
    rw [cumCoeff_add_pred h1, if_neg, zero_mul]
    intro h
    apply hP
    ext1
    rw [parts_eq_singleton_of_card P h, Finpartition.indiscrete_parts]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem card_filter_not_mem {ι : Type*} [DecidableEq ι] {U : Finset ι} (P : Finpartition U)
    {a : ι} (ha : a ∈ U) : (P.parts.filter (fun D => a ∉ D)).card = P.parts.card - 1 := by
  obtain ⟨B, ⟨hB, haB⟩, huniq⟩ := P.existsUnique_mem ha
  have h1 : P.parts.filter (fun D => a ∈ D) = {B} := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h; exact huniq E h
    · rintro rfl; exact ⟨hB, haB⟩
  have := Finset.card_filter_add_card_filter_not (s := P.parts) (fun D => a ∈ D)
  rw [h1, Finset.card_singleton] at this
  omega

theorem recursion {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (hm : m ∅ = 1)
    (a : ι) (S : Finset ι) (ha : a ∉ S) :
    m (insert a S) = ∑ J ∈ S.powerset, fcum m (insert a J) * m (S \ J) := by
  set U := insert a S with hUdef
  have haU : a ∈ U := Finset.mem_insert_self _ _
  -- Step A: reindex J ↦ S \ J
  have hA : ∑ J ∈ S.powerset, fcum m (insert a J) * m (S \ J) =
      ∑ D ∈ S.powerset, fcum m (insert a (S \ D)) * m D := by
    refine Finset.sum_nbij' (fun J => S \ J) (fun D => S \ D) ?_ ?_ ?_ ?_ ?_
    · intro J _; simp [Finset.sdiff_subset]
    · intro D _; simp [Finset.sdiff_subset]
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ)
    · intro D hD; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hD)
    · intro J hJ
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ)]
  -- Step B: split off D = ∅
  have hB : ∑ D ∈ S.powerset, fcum m (insert a (S \ D)) * m D =
      fcum m U + ∑ D ∈ S.powerset.filter (fun D => D.Nonempty),
        fcum m (insert a (S \ D)) * m D := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun D => D.Nonempty), add_comm]
    congr 1
    have : S.powerset.filter (fun D => ¬ D.Nonempty) = {∅} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [this, Finset.sum_singleton, Finset.sdiff_empty, hm, mul_one]
  -- Step C: block lemma
  have hC := block_sum U (fun D X => if a ∈ D then 0 else
    cumCoeff X.card * (m D * ∏ A ∈ X, m A))
  rw [split_insert a S ha] at hC
  simp only [Finset.mem_insert_self, if_true, Finset.sum_const_zero, add_zero] at hC
  have hR : ∑ D ∈ S.powerset.filter (fun D => D.Nonempty),
      ∑ Q : Finpartition (U \ D), (if a ∈ D then (0:ℝ) else
        cumCoeff Q.parts.card * (m D * ∏ A ∈ Q.parts, m A)) =
      ∑ D ∈ S.powerset.filter (fun D => D.Nonempty), fcum m (insert a (S \ D)) * m D := by
    refine Finset.sum_congr rfl ?_
    intro D hD
    have haD : a ∉ D := fun h => ha ((Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1) h)
    simp only [haD, if_false]
    have hUD : U \ D = insert a (S \ D) := Finset.insert_sdiff_of_notMem _ haD
    rw [fcum, Finset.sum_mul]
    rw [hUD]
    refine Finset.sum_congr rfl ?_
    intro Q _
    ring
  have hL : ∀ P : Finpartition U, ∑ D ∈ P.parts, (if a ∈ D then (0:ℝ) else
      cumCoeff (P.parts.erase D).card * (m D * ∏ A ∈ P.parts.erase D, m A)) =
      ((P.parts.card - 1 : ℕ) : ℝ) * cumCoeff (P.parts.card - 1) * ∏ A ∈ P.parts, m A := by
    intro P
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => cumCoeff (P.parts.card - 1) * ∏ A ∈ P.parts, m A)]
    · rw [Finset.sum_const, card_filter_not_mem P haU, nsmul_eq_mul]; ring
    · intro D hD
      have hD' := (Finset.mem_filter.1 hD).1
      rw [Finset.card_erase_of_mem hD', Finset.mul_prod_erase _ _ hD']
  rw [← sum_one_part U ⟨a, haU⟩ m, hA, hB, ← hR, ← hC, fcum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [hL P]; ring

theorem filter_mem_singleton {ι : Type*} [DecidableEq ι] {U : Finset ι} (P : Finpartition U)
    {a : ι} (ha : a ∈ U) : ∃ B ∈ P.parts, P.parts.filter (fun D => a ∈ D) = {B} := by
  obtain ⟨B, ⟨hB, haB⟩, huniq⟩ := P.existsUnique_mem ha
  refine ⟨B, hB, ?_⟩
  ext E
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro h; exact huniq E h
  · rintro rfl; exact ⟨hB, haB⟩

theorem sum_fp_congr {ι : Type*} [DecidableEq ι] {T₁ T₂ : Finset ι} (h : T₁ = T₂)
    (F : Finset (Finset ι) → ℝ) :
    ∑ Q : Finpartition T₁, F Q.parts = ∑ Q : Finpartition T₂, F Q.parts := by
  subst h; rfl

theorem insert_identity {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ)
    (a : ι) (S : Finset ι) (ha : a ∉ S) (hS : S.Nonempty) :
    ∑ P : Finpartition S, cumCoeff P.parts.card *
      ∑ B ∈ P.parts, (∏ j ∈ P.parts.erase B, m j) • (m (insert a B) - m {a} * m B) =
      fcum m (insert a S) := by
  set U := insert a S with hUdef
  have haU : a ∈ U := Finset.mem_insert_self _ _
  set T : Finset ι → ℝ := fun J => ∑ Q : Finpartition (S \ J),
    cumCoeff (Q.parts.card + 1) * ∏ A ∈ Q.parts, m A with hT
  -- (1) expansion of fcum m U
  have h1 : fcum m U = ∑ J ∈ S.powerset, m (insert a J) * T J := by
    have hC := block_sum U (fun D X => if a ∈ D then
      cumCoeff (X.card + 1) * (m D * ∏ A ∈ X, m A) else 0)
    rw [split_insert a S ha] at hC
    have hz : ∑ D ∈ S.powerset.filter (fun D => D.Nonempty),
        ∑ Q : Finpartition (U \ D), (if a ∈ D then
          cumCoeff (Q.parts.card + 1) * (m D * ∏ A ∈ Q.parts, m A) else (0:ℝ)) = 0 := by
      refine Finset.sum_eq_zero (fun D hD => ?_)
      have haD : a ∉ D := fun h => ha ((Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1) h)
      simp [haD]
    rw [hz, zero_add] at hC
    have hL : ∀ P : Finpartition U, ∑ D ∈ P.parts, (if a ∈ D then
        cumCoeff ((P.parts.erase D).card + 1) * (m D * ∏ A ∈ P.parts.erase D, m A) else (0:ℝ)) =
        cumCoeff P.parts.card * ∏ A ∈ P.parts, m A := by
      intro P
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      obtain ⟨B, hB, hfil⟩ := filter_mem_singleton P haU
      have hpos : 1 ≤ P.parts.card := Finset.card_pos.2 ⟨B, hB⟩
      rw [hfil, Finset.sum_singleton, Finset.card_erase_of_mem hB, Nat.sub_add_cancel hpos,
        Finset.mul_prod_erase _ _ hB]
    rw [fcum, ← Finset.sum_congr rfl (fun P _ => hL P), hC]
    refine Finset.sum_congr rfl (fun J hJ => ?_)
    have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.1 hJ h)
    have hUJ : U \ insert a J = S \ J := by
      ext x
      simp only [hUdef, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rw [not_or] at h2
        rcases h1 with rfl | h1
        · exact absurd rfl h2.1
        · exact ⟨h1, h2.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (rfl | h3)
        · exact ha h1
        · exact h2 h3
    simp only [Finset.mem_insert_self, if_true]
    rw [sum_fp_congr hUJ (fun X => cumCoeff (X.card + 1) * (m (insert a J) * ∏ A ∈ X, m A)),
      hT, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    ring
  -- (2) per-partition expansion of the derivative side
  have hP : ∀ P : Finpartition S, cumCoeff P.parts.card *
      ∑ B ∈ P.parts, (∏ j ∈ P.parts.erase B, m j) • (m (insert a B) - m {a} * m B) =
      ∑ B ∈ P.parts, cumCoeff ((P.parts.erase B).card + 1) *
          (m (insert a B) * ∏ A ∈ P.parts.erase B, m A) +
        m {a} * (cumCoeff (P.parts.card + 1) * ∏ A ∈ P.parts, m A) := by
    intro P
    have hpos : 1 ≤ P.parts.card := Finset.card_pos.2 (P.parts_nonempty hS.ne_empty)
    have e1 : ∀ B ∈ P.parts, cumCoeff ((P.parts.erase B).card + 1) = cumCoeff P.parts.card := by
      intro B hB; rw [Finset.card_erase_of_mem hB, Nat.sub_add_cancel hpos]
    have e2 : ∀ B ∈ P.parts, (∏ j ∈ P.parts.erase B, m j) * (m {a} * m B) =
        m {a} * ∏ A ∈ P.parts, m A := by
      intro B hB; rw [← Finset.mul_prod_erase _ _ hB]; ring
    calc cumCoeff P.parts.card *
          ∑ B ∈ P.parts, (∏ j ∈ P.parts.erase B, m j) • (m (insert a B) - m {a} * m B)
        = ∑ B ∈ P.parts, (cumCoeff P.parts.card * (m (insert a B) * ∏ A ∈ P.parts.erase B, m A)
            - cumCoeff P.parts.card * ((∏ j ∈ P.parts.erase B, m j) * (m {a} * m B))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun B _ => ?_)
          rw [smul_eq_mul]; ring
      _ = ∑ B ∈ P.parts, (cumCoeff ((P.parts.erase B).card + 1) *
              (m (insert a B) * ∏ A ∈ P.parts.erase B, m A)
            - cumCoeff P.parts.card * (m {a} * ∏ A ∈ P.parts, m A)) :=
          Finset.sum_congr rfl (fun B hB => by rw [e1 B hB, e2 B hB])
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, cumCoeff_succ_of_pos hpos]
          ring
  rw [Finset.sum_congr rfl (fun P _ => hP P), Finset.sum_add_distrib, ← Finset.mul_sum]
  -- first part via block lemma on S
  have hC2 := block_sum S (fun B X => cumCoeff (X.card + 1) * (m (insert a B) * ∏ A ∈ X, m A))
  rw [hC2, h1]
  -- split J = ∅
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun D => D.Nonempty)]
  have hfe : S.powerset.filter (fun D => ¬ D.Nonempty) = {∅} := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · intro h; exact h.2
    · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
  rw [hfe, Finset.sum_singleton]
  congr 1
  · refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    ring
  · rw [hT]
    simp only [insert_empty_eq]
    congr 1
    exact sum_fp_congr (Finset.sdiff_empty).symm (fun X => cumCoeff (X.card + 1) * ∏ A ∈ X, m A)

theorem hasDerivAt_fcum {ι : Type*} [DecidableEq ι] (m : ℝ → Finset ι → ℝ) (t₀ : ℝ)
    (a : ι) (S : Finset ι) (ha : a ∉ S) (hS : S.Nonempty)
    (hd : ∀ A ⊆ S, HasDerivAt (fun t => m t A) (m t₀ (insert a A) - m t₀ {a} * m t₀ A) t₀) :
    HasDerivAt (fun t => fcum (m t) S) (fcum (m t₀) (insert a S)) t₀ := by
  rw [← insert_identity (m t₀) a S ha hS]
  unfold fcum
  refine HasDerivAt.fun_sum (fun P _ => ?_)
  refine HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_finsetProd (fun A hA => hd A (P.le hA))

end AMPLD_FB

open AMPLowDeg.RankOne AMPLD_FB

theorem solution {ι : Type*} [DecidableEq ι] (m : ℝ → Finset ι → ℝ) (t₀ : ℝ)
    (a : ι) (S : Finset ι) (ha : a ∉ S) (hS : S.Nonempty)
    (hd : ∀ A ⊆ S, HasDerivAt (fun t => m t A) (m t₀ (insert a A) - m t₀ {a} * m t₀ A) t₀) :
    HasDerivAt (fun t => fcum (m t) S) (fcum (m t₀) (insert a S)) t₀ :=
  hasDerivAt_fcum m t₀ a S ha hS hd
