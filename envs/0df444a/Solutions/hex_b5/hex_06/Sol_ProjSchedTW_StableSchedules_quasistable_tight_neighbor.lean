-- Prove2me | solution 1 for ProjSchedTW.StableSchedules.quasistable_tight_neighbor
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:46:07.83305+00:00
-- url     : https://prove2.me/submissions/e8fbce0f-9116-42f3-81a1-4f9a8dbc8ca5

import Mathlib
import Definitions.hex_1a.hex_9b.Def_ProjSchedTW_StableSchedules_Project
import Definitions.hex_e6.hex_6d.Def_ProjSchedTW_StableSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.StableSchedules

lemma ev_aux (u v x y : ℝ) (huv : u ≤ v) (h : u < v ∨ x = y) :
    ∀ᶠ ε in nhds (0:ℝ), u + ε * x ≤ v + ε * y := by
  rcases h with h | h
  · have hc1 : Continuous fun ε : ℝ => u + ε * x := by fun_prop
    have hc2 : Continuous fun ε : ℝ => v + ε * y := by fun_prop
    exact (hc1.continuousAt.eventually_lt hc2.continuousAt (by simpa using h)).mono
      fun _ h => le_of_lt h
  · subst h
    exact Filter.Eventually.of_forall fun ε => by linarith

lemma res_transfer {n : ℕ} {K : Type} (P : Project n K) (S S' : Fin (n + 2) → ℝ)
    (hR : S ∈ resourceFeasibleSet P) (h0 : S' 0 = 0) (hnn : ∀ i, 0 ≤ S' i)
    (hO : scheduleOrder P S ⊆ scheduleOrder P S') : S' ∈ resourceFeasibleSet P := by
  refine ⟨h0, hnn, fun k t ht => ?_⟩
  have mem : ∀ (T : Fin (n + 2) → ℝ) (u : ℝ) (i : Fin (n + 2)),
      i ∈ activeSet P T u ↔ T i ≤ u ∧ u < T i + (P.p i : ℝ) := by
    intro T u i; simp [activeSet]
  by_cases hne : (activeSet P S' t).Nonempty
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (activeSet P S' t) S hne
    have hsub : activeSet P S' t ⊆ activeSet P S (S j) := by
      intro i hi
      rw [mem] at hi ⊢
      refine ⟨hmax i (by rw [mem]; exact hi), ?_⟩
      by_cases hij : i = j
      · subst hij
        have : (0:ℝ) < (P.p i : ℝ) := by linarith [hi.1, hi.2]
        linarith
      · by_contra hlt
        push Not at hlt
        have h1 : (i, j) ∈ scheduleOrder P S := ⟨hij, hlt⟩
        have h2 := hO h1
        have h3 := h2.2
        rw [mem] at hj
        simp only at h3
        linarith [hi.2, hj.1]
    calc usage P S' k t = ∑ i ∈ activeSet P S' t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S j), P.r i k := Finset.sum_le_sum_of_subset hsub
      _ = usage P S k (S j) := rfl
      _ ≤ P.R k := hR.2.2 k (S j) (hR.2.1 j)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [usage, hne]


lemma main_shift {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ)
    (hS : IsQuasistable P S) (z : Fin (n + 2) → ℝ) (z0 : z 0 = 0) (hz : ∃ i, z i ≠ 0)
    (h2 : ∀ i, 0 < S i ∨ z i = 0)
    (h3 : ∀ e ∈ P.E, (P.δ e.1 e.2 : ℝ) < S e.2 - S e.1 ∨ z e.1 = z e.2)
    (h4 : ∀ a b, S a + (P.p a : ℝ) ≤ S b → S a + (P.p a : ℝ) < S b ∨ z a = z b) : False := by
  have hnn : ∀ i, 0 ≤ S i := hS.1.1.2.1
  have hS0 : S 0 = 0 := hS.1.1.1
  have key : ∀ᶠ ε in nhds (0:ℝ),
      (∀ i, 0 ≤ S i + ε * z i) ∧
      (∀ e ∈ P.E, (P.δ e.1 e.2 : ℝ) ≤ (S e.2 + ε * z e.2) - (S e.1 + ε * z e.1)) ∧
      (∀ a b, S a + (P.p a : ℝ) ≤ S b → S a + (P.p a : ℝ) + ε * z a ≤ S b + ε * z b) := by
    refine (Filter.eventually_all.2 fun i => ?_).and
      ((((Filter.eventually_all_finset P.E).2 fun e he => ?_)).and
        (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_))
    · exact (ev_aux 0 (S i) 0 (z i) (hnn i) (h2 i |>.imp id Eq.symm)).mono
        fun ε h => by simpa using h
    · have hf : (P.δ e.1 e.2 : ℝ) ≤ S e.2 - S e.1 := hS.1.1.2.2 e he
      refine (ev_aux (S e.1 + (P.δ e.1 e.2 : ℝ)) (S e.2) (z e.1) (z e.2) (by linarith)
        ((h3 e he).imp (fun h => by linarith) id)).mono fun ε h => by linarith
    · by_cases h : S a + (P.p a : ℝ) ≤ S b
      · exact (ev_aux _ _ (z a) (z b) h (h4 a b h)).mono fun ε h' _ => h'
      · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 key
  obtain ⟨i0, hi0⟩ := hz
  have shiftOK : ∀ ε : ℝ, ε ≠ 0 →
      ((∀ i, 0 ≤ S i + ε * z i) ∧
      (∀ e ∈ P.E, (P.δ e.1 e.2 : ℝ) ≤ (S e.2 + ε * z e.2) - (S e.1 + ε * z e.1)) ∧
      (∀ a b, S a + (P.p a : ℝ) ≤ S b → S a + (P.p a : ℝ) + ε * z a ≤ S b + ε * z b)) →
      IsOrderPreservingShift P S (fun j => S j + ε * z j) := by
    intro ε hε Q
    have hO : scheduleOrder P S ⊆ scheduleOrder P (fun j => S j + ε * z j) := by
      intro e he
      have := Q.2.2 e.1 e.2 he.2
      exact ⟨he.1, by show S e.1 + ε * z e.1 + (P.p e.1 : ℝ) ≤ S e.2 + ε * z e.2; linarith⟩
    have h0 : (fun j => S j + ε * z j) 0 = 0 := by simp [hS0, z0]
    refine ⟨⟨hS.1, ⟨⟨h0, Q.1, Q.2.1⟩, res_transfer P S _ hS.1.2 h0 Q.1 hO⟩, ?_⟩, hO⟩
    intro heq
    have := congrFun heq i0
    simp at this
    rcases this with h | h
    · exact hε h
    · exact hi0 h
  have hε1 := shiftOK (r/2) (by positivity) (H (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith))
  have hε2 := shiftOK (-(r/2)) (by have : 0 < r/2 := by positivity
                                   linarith)
    (H (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith))
  refine hS.2 ⟨_, _, hε1, hε2, hε1.1.2.2, hε2.1.2.2, -1, by norm_num, ?_⟩
  funext j
  simp

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (S : Fin (n + 2) → ℝ) (hS : IsQuasistable P S) :
    (∀ i : Fin (n + 2),
      (∃ j, j ≠ i ∧ (S i + (P.p i : ℝ) = S j ∨ ((i, j) ∈ P.E ∧ S i + (P.δ i j : ℝ) = S j))) ∨
      (∃ h, h ≠ i ∧ (S i = S h + (P.p h : ℝ) ∨ ((h, i) ∈ P.E ∧ S i = S h + (P.δ h i : ℝ))))) ∧
    ∀ i : Fin (n + 2), ∃ z : ℤ, S i = z := by
  classical
  have hnn : ∀ i, 0 ≤ S i := hS.1.1.2.1
  have hS0 : S 0 = 0 := hS.1.1.1
  have feas : ∀ a b, (a, b) ∈ P.E → (P.δ a b : ℝ) ≤ S b - S a := fun a b h => hS.1.1.2.2 (a, b) h
  have pnn : ∀ a, (0:ℝ) ≤ (P.p a : ℝ) := fun a => Nat.cast_nonneg _
  constructor
  · intro i
    by_contra hne
    have s1 : ∀ a b, a = i → b ≠ i → S a + (P.p a : ℝ) ≠ S b := by
      intro a b ha hb heq; subst ha; exact hne (Or.inl ⟨b, hb, Or.inl heq⟩)
    have s2 : ∀ a b, a = i → b ≠ i → (a, b) ∈ P.E → S a + (P.δ a b : ℝ) ≠ S b := by
      intro a b ha hb he heq; subst ha; exact hne (Or.inl ⟨b, hb, Or.inr ⟨he, heq⟩⟩)
    have s3 : ∀ a b, b = i → a ≠ i → S b ≠ S a + (P.p a : ℝ) := by
      intro a b hb ha heq; subst hb; exact hne (Or.inr ⟨a, ha, Or.inl heq⟩)
    have s4 : ∀ a b, b = i → a ≠ i → (a, b) ∈ P.E → S b ≠ S a + (P.δ a b : ℝ) := by
      intro a b hb ha he heq; subst hb; exact hne (Or.inr ⟨a, ha, Or.inr ⟨he, heq⟩⟩)
    by_cases hi : i = 0
    · subst hi
      have pos : ∀ j, j ≠ 0 → 0 < S j := by
        intro j hj
        refine lt_of_le_of_ne (hnn j) (fun h => s1 0 j rfl hj ?_)
        rw [hS0, P.p_zero]; push_cast; linarith
      obtain ⟨z, zp, zn⟩ : ∃ z : Fin (n + 2) → ℝ, z 0 = 0 ∧ ∀ j, j ≠ 0 → z j = 1 :=
        ⟨fun j => if j = 0 then 0 else 1, by simp, fun j hj => by simp [hj]⟩
      have hl : Fin.last (n + 1) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      refine main_shift P S hS z zp ⟨Fin.last (n + 1), by rw [zn _ hl]; norm_num⟩ ?_ ?_ ?_
      · intro j
        by_cases hj : j = 0
        · right; rw [hj, zp]
        · left; exact pos j hj
      · intro e he
        obtain ⟨a, b⟩ := e
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · right; simp only; rw [ha, hb]
        · left; simp only
          exact lt_of_le_of_ne (feas a b he) (fun heq => s2 a b ha hb he (by linarith))
        · left; simp only
          exact lt_of_le_of_ne (feas a b he) (fun heq => s4 a b hb ha he (by linarith))
        · right; simp only; rw [zn a ha, zn b hb]
      · intro a b h
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · right; rw [ha, hb]
        · left; exact lt_of_le_of_ne h (s1 a b ha hb)
        · exfalso
          have := pos a ha
          rw [hb, hS0] at h
          linarith [pnn a]
        · right; rw [zn a ha, zn b hb]
    · have hSi : 0 < S i := by
        refine lt_of_le_of_ne (hnn i) (fun h => s3 0 i rfl (Ne.symm hi) ?_)
        rw [hS0, P.p_zero]; push_cast; linarith
      obtain ⟨z, zp, zn⟩ : ∃ z : Fin (n + 2) → ℝ, z i = 1 ∧ ∀ j, j ≠ i → z j = 0 :=
        ⟨fun j => if j = i then 1 else 0, by simp, fun j hj => by simp [hj]⟩
      refine main_shift P S hS z (zn 0 (Ne.symm hi)) ⟨i, by rw [zp]; norm_num⟩ ?_ ?_ ?_
      · intro j
        by_cases hj : j = i
        · left; rw [hj]; exact hSi
        · right; exact zn j hj
      · intro e he
        obtain ⟨a, b⟩ := e
        by_cases ha : a = i <;> by_cases hb : b = i
        · right; simp only; rw [ha, hb]
        · left; simp only
          exact lt_of_le_of_ne (feas a b he) (fun heq => s2 a b ha hb he (by linarith))
        · left; simp only
          exact lt_of_le_of_ne (feas a b he) (fun heq => s4 a b hb ha he (by linarith))
        · right; simp only; rw [zn a ha, zn b hb]
      · intro a b h
        by_cases ha : a = i <;> by_cases hb : b = i
        · right; rw [ha, hb]
        · left; exact lt_of_le_of_ne h (s1 a b ha hb)
        · left; exact lt_of_le_of_ne h (fun heq => s3 a b hb ha (by linarith))
        · right; rw [zn a ha, zn b hb]
  · by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    obtain ⟨z, zp, zn⟩ : ∃ z : Fin (n + 2) → ℝ, (∀ j, (∃ m : ℤ, S j = m) → z j = 0) ∧
        (∀ j, ¬ (∃ m : ℤ, S j = m) → z j = 1) :=
      ⟨fun j => if ∃ m : ℤ, S j = m then 0 else 1, fun j h => if_pos h, fun j h => if_neg h⟩
    refine main_shift P S hS z (zp 0 ⟨0, by simp [hS0]⟩) ⟨i0, by
        rw [zn i0 (fun ⟨m, hm⟩ => hi0 m hm)]; norm_num⟩ ?_ ?_ ?_
    · intro j
      by_cases hj : ∃ m : ℤ, S j = m
      · right; exact zp j hj
      · left
        refine lt_of_le_of_ne (hnn j) (fun h => hj ⟨0, ?_⟩)
        rw [← h]; simp
    · intro e he
      obtain ⟨a, b⟩ := e
      by_cases ha : ∃ m : ℤ, S a = m <;> by_cases hb : ∃ m : ℤ, S b = m
      · right; simp only; rw [zp a ha, zp b hb]
      · left; simp only
        obtain ⟨m, hm⟩ := ha
        exact lt_of_le_of_ne (feas a b he) (fun heq => hb ⟨P.δ a b + m, by push_cast; linarith⟩)
      · left; simp only
        obtain ⟨m, hm⟩ := hb
        exact lt_of_le_of_ne (feas a b he) (fun heq => ha ⟨m - P.δ a b, by push_cast; linarith⟩)
      · right; simp only; rw [zn a ha, zn b hb]
    · intro a b h
      by_cases ha : ∃ m : ℤ, S a = m <;> by_cases hb : ∃ m : ℤ, S b = m
      · right; rw [zp a ha, zp b hb]
      · left
        obtain ⟨m, hm⟩ := ha
        exact lt_of_le_of_ne h (fun heq => hb ⟨m + P.p a, by push_cast; linarith⟩)
      · left
        obtain ⟨m, hm⟩ := hb
        exact lt_of_le_of_ne h (fun heq => ha ⟨m - P.p a, by push_cast; linarith⟩)
      · right; rw [zn a ha, zn b hb]

end ProjSchedTW.StableSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.StableSchedules.Project n K)
    (S : Fin (n + 2) → ℝ) (hS : ProjSchedTW.StableSchedules.IsQuasistable P S) :
    (∀ i : Fin (n + 2),
      (∃ j, j ≠ i ∧ (S i + (P.p i : ℝ) = S j ∨ ((i, j) ∈ P.E ∧ S i + (P.δ i j : ℝ) = S j))) ∨
      (∃ h, h ≠ i ∧ (S i = S h + (P.p h : ℝ) ∨ ((h, i) ∈ P.E ∧ S i = S h + (P.δ h i : ℝ))))) ∧
    ∀ i : Fin (n + 2), ∃ z : ℤ, S i = z :=
  ProjSchedTW.StableSchedules.main P S hS
