-- Prove2me | solution 1 for SchedSurvey.OPmtn.finite_termination
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:17.166279+00:00
-- url     : https://prove2.me/submissions/85b6ed74-22b8-47a3-84aa-29ba3ccfc693

import Mathlib
import Definitions.hex_db.hex_34.Def_SchedSurvey_OPmtn_Model
namespace SchedSurvey.OPmtn

lemma reduce_eq {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    reduce P S δ i j = P i j - (if (i, j) ∈ S then min (P i j) δ else 0) := by
  classical
  unfold reduce
  split_ifs with h
  · rcases le_total (P i j) δ with hh | hh
    · rw [min_eq_left hh, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hh, max_eq_right (by linarith)]
  · ring

lemma row_reduce {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) :
    rowSum (reduce P S δ) i = rowSum P i - ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) := by
  unfold rowSum; simp only [reduce_eq, Finset.sum_sub_distrib]

lemma col_reduce {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) :
    colSum (reduce P S δ) j = colSum P j - ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) := by
  unfold colSum; simp only [reduce_eq, Finset.sum_sub_distrib]

lemma row_ind_one {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (h : (S.filter (fun x => x.1 = i)).card = 1) :
    ∃ x ∈ S, x.1 = i ∧ ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) = min (P i x.2) δ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hxm : x ∈ S.filter (fun x => x.1 = i) := by rw [hx]; simp
  rw [Finset.mem_filter] at hxm
  refine ⟨x, hxm.1, hxm.2, ?_⟩
  rw [Finset.sum_eq_single x.2]
  · rw [if_pos (by rw [← hxm.2]; exact hxm.1)]
  · intro j _ hj
    rw [if_neg]
    intro hm
    have : (i, j) ∈ S.filter (fun x => x.1 = i) := by simp [hm]
    rw [hx, Finset.mem_singleton] at this
    exact hj (by rw [← this])
  · simp

lemma row_ind_zero {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (h : (S.filter (fun x => x.1 = i)).card = 0) :
    ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro hm
  have : (i, j) ∈ S.filter (fun x => x.1 = i) := by simp [hm]
  rw [Finset.card_eq_zero.mp h] at this
  simp at this

lemma col_ind_one {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) (h : (S.filter (fun x => x.2 = j)).card = 1) :
    ∃ x ∈ S, x.2 = j ∧ ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) = min (P x.1 j) δ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hxm : x ∈ S.filter (fun x => x.2 = j) := by rw [hx]; simp
  rw [Finset.mem_filter] at hxm
  refine ⟨x, hxm.1, hxm.2, ?_⟩
  rw [Finset.sum_eq_single x.1]
  · rw [if_pos (by rw [← hxm.2]; exact hxm.1)]
  · intro i _ hi
    rw [if_neg]
    intro hm
    have : (i, j) ∈ S.filter (fun x => x.2 = j) := by simp [hm]
    rw [hx, Finset.mem_singleton] at this
    exact hi (by rw [← this])
  · simp

lemma col_ind_zero {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) (h : (S.filter (fun x => x.2 = j)).card = 0) :
    ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  intro hm
  have : (i, j) ∈ S.filter (fun x => x.2 = j) := by simp [hm]
  rw [Finset.card_eq_zero.mp h] at this
  simp at this

/-- each row sum of `P'` is `≤ C - δ`, with equality on tight rows -/
lemma row_step {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hadm : Admissible P C S δ) (i : Fin m) :
    rowSum (reduce P S δ) i ≤ C - δ ∧ (rowSum P i = C → rowSum (reduce P S δ) i = C - δ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  rw [row_reduce]
  have hle := (hS.2.1 i).1
  have hrow := hC.1 i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · rw [row_ind_zero P S δ i h0]
    have hno : ∀ x ∈ S, x.1 ≠ i := by
      intro x hx hxi
      have : x ∈ S.filter (fun x => x.1 = i) := by simp [hx, hxi]
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    have := h3 i hno
    refine ⟨by linarith, fun ht => ?_⟩
    have := (hS.2.1 i).2 ht; omega
  · obtain ⟨x, hxS, hxi, hsum⟩ := row_ind_one P S δ i h1'
    rw [hsum]
    subst hxi
    by_cases ht : rowSum P x.1 = C
    · have := h1 x hxS (Or.inl ht)
      rw [min_eq_right this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := (h2 x hxS).1 ht
      refine ⟨?_, fun h => absurd h ht⟩
      rcases le_total (P x.1 x.2) δ with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith

lemma col_step {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hadm : Admissible P C S δ) (j : Fin n) :
    colSum (reduce P S δ) j ≤ C - δ ∧ (colSum P j = C → colSum (reduce P S δ) j = C - δ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  rw [col_reduce]
  have hle := (hS.2.2 j).1
  have hcol := hC.2.1 j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · rw [col_ind_zero P S δ j h0]
    have hno : ∀ x ∈ S, x.2 ≠ j := by
      intro x hx hxj
      have : x ∈ S.filter (fun x => x.2 = j) := by simp [hx, hxj]
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    have := h4 j hno
    refine ⟨by linarith, fun ht => ?_⟩
    have := (hS.2.2 j).2 ht; omega
  · obtain ⟨x, hxS, hxj, hsum⟩ := col_ind_one P S δ j h1'
    rw [hsum]
    subst hxj
    by_cases ht : colSum P x.2 = C
    · have := h1 x hxS (Or.inr ht)
      rw [min_eq_right this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := (h2 x hxS).2 ht
      refine ⟨?_, fun h => absurd h ht⟩
      rcases le_total (P x.1 x.2) δ with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith

theorem delta_step_aux {m n : ℕ} (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (C : ℝ) (hC : IsMaxLoad P C) (S : Finset (Fin m × Fin n))
    (hS : IsDecrementingSet P C S) (δ : ℝ) (hδ : 0 < δ) (hadm : Admissible P C S δ) :
    IsMaxLoad (reduce P S δ) (C - δ) ∧ ∀ i j, 0 ≤ reduce P S δ i j := by
  classical
  refine ⟨⟨fun i => (row_step P C hC S hS δ hadm i).1, fun j => (col_step P C hC S hS δ hadm j).1, ?_⟩, ?_⟩
  · rcases hC.2.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, (row_step P C hC S hS δ hadm i).2 hi⟩
    · exact Or.inr ⟨j, (col_step P C hC S hS δ hadm j).2 hj⟩
  · intro i j
    unfold reduce
    split_ifs
    · exact le_max_left _ _
    · exact hP i j


open Filter Topology in
lemma ev_add_le (a b : ℝ) (h : a < b) : ∀ᶠ ε in 𝓝[>] (0:ℝ), a + ε ≤ b := by
  have : ∀ᶠ ε in 𝓝 (0:ℝ), ε < b - a := eventually_lt_nhds (by linarith)
  exact Filter.Eventually.mono (nhdsWithin_le_nhds this) (fun ε hε => by linarith)

open Filter Topology in
/-- At a maximal admissible `δ`, some constraint is tight. -/
lemma event {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hmax : IsMaxAdmissible P C S δ) :
    (∃ x ∈ S, P x.1 x.2 ≤ δ) ∨ (∃ i, (∀ x ∈ S, x.1 ≠ i) ∧ δ = C - rowSum P i) ∨
      (∃ j, (∀ x ∈ S, x.2 ≠ j) ∧ δ = C - colSum P j) := by
  classical
  by_contra hne
  simp only [not_or, not_exists, not_and, not_le] at hne
  obtain ⟨hE1, hE2, hE3⟩ := hne
  obtain ⟨hadm, hmx⟩ := hmax
  have hrow3 : ∀ i, (∀ x ∈ S, x.1 ≠ i) → δ < C - rowSum P i := fun i hi =>
    lt_of_le_of_ne (hadm.2.2.1 i hi) (hE2 i hi)
  have hcol3 : ∀ j, (∀ x ∈ S, x.2 ≠ j) → δ < C - colSum P j := fun j hj =>
    lt_of_le_of_ne (hadm.2.2.2 j hj) (hE3 j hj)
  have h1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : Fin m × Fin n, x ∈ S → δ + ε ≤ P x.1 x.2 := by
    rw [Filter.eventually_all]
    intro x
    by_cases hx : x ∈ S
    · exact (ev_add_le δ _ (hE1 x hx)).mono (fun ε h _ => h)
    · exact Filter.Eventually.of_forall (fun ε h => absurd h hx)
  have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : Fin m, (∀ x ∈ S, x.1 ≠ i) → δ + ε ≤ C - rowSum P i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : ∀ x ∈ S, x.1 ≠ i
    · exact (ev_add_le δ _ (hrow3 i hi)).mono (fun ε h _ => h)
    · exact Filter.Eventually.of_forall (fun ε h => absurd h hi)
  have h3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j : Fin n, (∀ x ∈ S, x.2 ≠ j) → δ + ε ≤ C - colSum P j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : ∀ x ∈ S, x.2 ≠ j
    · exact (ev_add_le δ _ (hcol3 j hj)).mono (fun ε h _ => h)
    · exact Filter.Eventually.of_forall (fun ε h => absurd h hj)
  have h4 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε1, hε2, hε3, hε4⟩ := (h1.and (h2.and (h3.and h4))).exists
  have hadm' : Admissible P C S (δ + ε) := by
    refine ⟨fun x hx _ => hε1 x hx, fun x hx => ⟨fun _ => ?_, fun _ => ?_⟩, hε2, hε3⟩
    · have := hε1 x hx; have := hC.1 x.1; linarith
    · have := hε1 x hx; have := hC.2.1 x.2; linarith
  have := hmx _ hadm'
  linarith

end SchedSurvey.OPmtn

open SchedSurvey.OPmtn

theorem solution {m n : ℕ} (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (C : ℝ) (hC : IsMaxLoad P C) :
    ∃ N : ℕ, ∀ (k : ℕ) (Ps : ℕ → Fin m → Fin n → ℝ) (Ss : ℕ → Finset (Fin m × Fin n))
      (δs : ℕ → ℝ), Ps 0 = P →
      (∀ t < k, Ps t ≠ 0 ∧
        IsDecrementingSet (Ps t) (C - ∑ s ∈ Finset.range t, δs s) (Ss t) ∧
        IsMaxAdmissible (Ps t) (C - ∑ s ∈ Finset.range t, δs s) (Ss t) (δs t) ∧
        Ps (t + 1) = reduce (Ps t) (Ss t) (δs t)) →
      k ≤ N := by
  classical
  refine ⟨m * n + m + n, ?_⟩
  intro k Ps Ss δs h0 hstep
  set Ct : ℕ → ℝ := fun t => C - ∑ s ∈ Finset.range t, δs s with hCt
  have hCs : ∀ t, Ct (t + 1) = Ct t - δs t := by
    intro t; simp only [hCt, Finset.sum_range_succ]; ring
  -- positivity of each δ and the tight event
  have hpos : ∀ t < k, IsMaxLoad (Ps t) (Ct t) → 0 < δs t := by
    intro t ht hML
    obtain ⟨-, hdec, hmax, -⟩ := hstep t ht
    rcases event (Ps t) (Ct t) hML (Ss t) hdec (δs t) hmax with ⟨x, hx, hle⟩ | ⟨i, hi, he⟩ | ⟨j, hj, he⟩
    · exact lt_of_lt_of_le (hdec.1 x hx) hle
    · have hc0 : (Finset.filter (fun x => x.1 = i) (Ss t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x hx => hi x hx
      have hns : rowSum (Ps t) i ≠ Ct t := fun h => by
        have := (hdec.2.1 i).2 h; omega
      have := hML.1 i
      rw [he]; exact sub_pos.mpr (lt_of_le_of_ne this hns)
    · have hc0 : (Finset.filter (fun x => x.2 = j) (Ss t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x hx => hj x hx
      have hns : colSum (Ps t) j ≠ Ct t := fun h => by
        have := (hdec.2.2 j).2 h; omega
      have := hML.2.1 j
      rw [he]; exact sub_pos.mpr (lt_of_le_of_ne this hns)
  -- invariant
  have inv : ∀ t ≤ k, IsMaxLoad (Ps t) (Ct t) ∧ ∀ i j, 0 ≤ Ps t i j := by
    intro t
    induction t with
    | zero => intro _; rw [h0]; exact ⟨by simpa [hCt] using hC, hP⟩
    | succ t ih =>
      intro ht
      obtain ⟨hML, hnn⟩ := ih (by omega)
      obtain ⟨-, hdec, hmax, hnext⟩ := hstep t (by omega)
      rw [hnext, hCs]
      exact delta_step_aux (Ps t) hnn (Ct t) hML (Ss t) hdec (δs t)
        (hpos t (by omega) hML) hmax.1
  -- potential
  let Φ : ℕ → ℕ := fun t =>
    (Finset.univ.filter (fun x : Fin m × Fin n => Ps t x.1 x.2 = 0)).card +
    (Finset.univ.filter (fun i : Fin m => rowSum (Ps t) i = Ct t)).card +
    (Finset.univ.filter (fun j : Fin n => colSum (Ps t) j = Ct t)).card
  have hbound : ∀ t, Φ t ≤ m * n + m + n := by
    intro t
    have a1 := Finset.card_filter_le (Finset.univ : Finset (Fin m × Fin n))
      (fun x : Fin m × Fin n => Ps t x.1 x.2 = 0)
    have a2 := Finset.card_filter_le (Finset.univ : Finset (Fin m))
      (fun i : Fin m => rowSum (Ps t) i = Ct t)
    have a3 := Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun j : Fin n => colSum (Ps t) j = Ct t)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at a1 a2 a3
    show _ + _ + _ ≤ _
    omega
  have hinc : ∀ t < k, Φ t + 1 ≤ Φ (t + 1) := by
    intro t ht
    obtain ⟨hML, hnn⟩ := inv t (by omega)
    obtain ⟨-, hdec, hmax, hnext⟩ := hstep t ht
    have hδ := hpos t ht hML
    -- zeros persist
    have hZ : Finset.univ.filter (fun x : Fin m × Fin n => Ps t x.1 x.2 = 0) ⊆
        Finset.univ.filter (fun x : Fin m × Fin n => Ps (t + 1) x.1 x.2 = 0) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hnext]; unfold reduce
      split_ifs
      · rw [hx]; simp [hδ.le]
      · exact hx
    have hR : Finset.univ.filter (fun i : Fin m => rowSum (Ps t) i = Ct t) ⊆
        Finset.univ.filter (fun i : Fin m => rowSum (Ps (t + 1)) i = Ct (t + 1)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hnext, hCs]
      exact (row_step (Ps t) (Ct t) hML (Ss t) hdec (δs t) hmax.1 i).2 hi
    have hK : Finset.univ.filter (fun j : Fin n => colSum (Ps t) j = Ct t) ⊆
        Finset.univ.filter (fun j : Fin n => colSum (Ps (t + 1)) j = Ct (t + 1)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hnext, hCs]
      exact (col_step (Ps t) (Ct t) hML (Ss t) hdec (δs t) hmax.1 j).2 hj
    have c1 := Finset.card_le_card hZ
    have c2 := Finset.card_le_card hR
    have c3 := Finset.card_le_card hK
    show _ + _ + _ + 1 ≤ _ + _ + _
    rcases event (Ps t) (Ct t) hML (Ss t) hdec (δs t) hmax with ⟨x, hx, hle⟩ | ⟨i, hi, he⟩ | ⟨j, hj, he⟩
    · have hss : Finset.univ.filter (fun x : Fin m × Fin n => Ps t x.1 x.2 = 0) ⊂
          Finset.univ.filter (fun x : Fin m × Fin n => Ps (t + 1) x.1 x.2 = 0) := by
        rw [Finset.ssubset_iff_of_subset hZ]
        refine ⟨x, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hnext]; unfold reduce
          rw [if_pos (by simpa using hx)]
          exact max_eq_left (by linarith)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_of_gt (hdec.1 x hx)
      have := Finset.card_lt_card hss
      omega
    · have hc0 : (Finset.filter (fun x => x.1 = i) (Ss t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x hx => hi x hx
      have hss : Finset.univ.filter (fun i : Fin m => rowSum (Ps t) i = Ct t) ⊂
          Finset.univ.filter (fun i : Fin m => rowSum (Ps (t + 1)) i = Ct (t + 1)) := by
        rw [Finset.ssubset_iff_of_subset hR]
        refine ⟨i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hnext, row_reduce, row_ind_zero _ _ _ i hc0, hCs, he]; ring
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          have := (hdec.2.1 i).2 h; omega
      have := Finset.card_lt_card hss
      omega
    · have hc0 : (Finset.filter (fun x => x.2 = j) (Ss t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x hx => hj x hx
      have hss : Finset.univ.filter (fun j : Fin n => colSum (Ps t) j = Ct t) ⊂
          Finset.univ.filter (fun j : Fin n => colSum (Ps (t + 1)) j = Ct (t + 1)) := by
        rw [Finset.ssubset_iff_of_subset hK]
        refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hnext, col_reduce, col_ind_zero _ _ _ j hc0, hCs, he]; ring
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          have := (hdec.2.2 j).2 h; omega
      have := Finset.card_lt_card hss
      omega
  have hgrow : ∀ t ≤ k, t ≤ Φ t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have := ih (by omega)
      have := hinc t (by omega)
      omega
  exact le_trans (hgrow k le_rfl) (hbound k)

