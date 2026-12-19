-- Prove2me | solution 1 for LinearSAT.tseitin_projection
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:08:46.911238+00:00
-- url     : https://prove2.me/submissions/2d013df8-e663-4a60-922f-4babc13df178

import Definitions.hex_64.hex_9b.Def_LinearSAT_Tseitin

open AtlasA.RAM LinearSAT

private theorem holds_union {w : Nat → Bool} {D₁ D₂ : CNF} :
    Holds w (D₁ ∪ D₂) ↔ Holds w D₁ ∧ Holds w D₂ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (Finset.mem_union_left _ hc),
           fun c hc => h c (Finset.mem_union_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · exact h1 c hc1
    · exact h2 c hc2

private theorem holds_copyClauses {w : Nat → Bool} {z a : Nat} :
    Holds w (copyClauses z a) ↔ w z = w a := by
  unfold Holds copyClauses
  constructor
  · intro h
    have h1 := h {(z, false), (a, true)} (by simp)
    have h2 := h {(z, true), (a, false)} (by simp)
    rcases h1 with ⟨l1, hl1, hv1⟩
    rcases h2 with ⟨l2, hl2, hv2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
    rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;>
      cases hwz : w z <;> cases hwa : w a <;> simp_all
  · intro heq c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · cases hwz : w z
      · exact ⟨(z, false), by simp, hwz⟩
      · exact ⟨(a, true), by simp, heq.symm.trans hwz⟩
    · cases hwz : w z
      · exact ⟨(a, false), by simp, heq.symm.trans hwz⟩
      · exact ⟨(z, true), by simp, hwz⟩

private theorem holds_notClauses {w : Nat → Bool} {z a : Nat} :
    Holds w (notClauses z a) ↔ w z = !(w a) := by
  unfold Holds notClauses
  constructor
  · intro h
    have h1 := h {(z, false), (a, false)} (by simp)
    have h2 := h {(z, true), (a, true)} (by simp)
    rcases h1 with ⟨l1, hl1, hv1⟩
    rcases h2 with ⟨l2, hl2, hv2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
    rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;>
      cases hwz : w z <;> cases hwa : w a <;> simp_all
  · intro heq c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · cases hwa : w a
      · exact ⟨(a, false), by simp, hwa⟩
      · exact ⟨(z, false), by simp, by simp [heq, hwa]⟩
    · cases hwa : w a
      · exact ⟨(z, true), by simp, by simp [heq, hwa]⟩
      · exact ⟨(a, true), by simp, hwa⟩

private theorem holds_andClauses {w : Nat → Bool} {z a b : Nat} :
    Holds w (andClauses z a b) ↔ w z = (w a && w b) := by
  unfold Holds andClauses
  constructor
  · intro h
    have h1 := h {(z, false), (a, true)} (by simp)
    have h2 := h {(z, false), (b, true)} (by simp)
    have h3 := h {(z, true), (a, false), (b, false)} (by simp)
    rcases h1 with ⟨l1, hl1, hv1⟩
    rcases h2 with ⟨l2, hl2, hv2⟩
    rcases h3 with ⟨l3, hl3, hv3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2 hl3
    rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;>
      rcases hl3 with rfl | rfl | rfl <;>
      cases hwz : w z <;> cases hwa : w a <;> cases hwb : w b <;> simp_all
  · intro heq c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · cases hwa : w a
      · exact ⟨(z, false), by simp, by simp [heq, hwa]⟩
      · exact ⟨(a, true), by simp, hwa⟩
    · cases hwb : w b
      · exact ⟨(z, false), by simp, by simp [heq, hwb]⟩
      · exact ⟨(b, true), by simp, hwb⟩
    · cases hwa : w a
      · exact ⟨(a, false), by simp, hwa⟩
      · cases hwb : w b
        · exact ⟨(b, false), by simp, hwb⟩
        · exact ⟨(z, true), by simp, by simp [heq, hwa, hwb]⟩

private theorem holds_orClauses {w : Nat → Bool} {z a b : Nat} :
    Holds w (orClauses z a b) ↔ w z = (w a || w b) := by
  unfold Holds orClauses
  constructor
  · intro h
    have h1 := h {(z, true), (a, false)} (by simp)
    have h2 := h {(z, true), (b, false)} (by simp)
    have h3 := h {(z, false), (a, true), (b, true)} (by simp)
    rcases h1 with ⟨l1, hl1, hv1⟩
    rcases h2 with ⟨l2, hl2, hv2⟩
    rcases h3 with ⟨l3, hl3, hv3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl1 hl2 hl3
    rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;>
      rcases hl3 with rfl | rfl | rfl <;>
      cases hwz : w z <;> cases hwa : w a <;> cases hwb : w b <;> simp_all
  · intro heq c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · cases hwa : w a
      · exact ⟨(a, false), by simp, hwa⟩
      · exact ⟨(z, true), by simp, by simp [heq, hwa]⟩
    · cases hwb : w b
      · exact ⟨(b, false), by simp, hwb⟩
      · exact ⟨(z, true), by simp, by simp [heq, hwb]⟩
    · cases hwa : w a
      · cases hwb : w b
        · exact ⟨(z, false), by simp, by simp [heq, hwa, hwb]⟩
        · exact ⟨(b, true), by simp, hwb⟩
      · exact ⟨(a, true), by simp, hwa⟩

private theorem constraints_sound :
    ∀ (f : BF) (k : Nat) (w : Nat → Bool),
      Holds w (constraints f k) → w (gate k) = f.val (fun i => w (2 * i))
  | .var i, k, w, h => by
    simpa [constraints, BF.val] using holds_copyClauses.mp h
  | .const b, k, w, h => by
    have h1 := h {(gate k, b)} (by simp [constraints])
    rcases h1 with ⟨l, hl, hv⟩
    rw [Finset.mem_singleton] at hl
    subst hl
    exact hv
  | .neg f, k, w, h => by
    rw [constraints, holds_union] at h
    rw [holds_notClauses.mp h.1, constraints_sound f (k + 1) w h.2]
    rfl
  | .both f g, k, w, h => by
    rw [constraints, holds_union, holds_union] at h
    rw [holds_andClauses.mp h.1,
        constraints_sound f (k + 1) w h.2.1,
        constraints_sound g (k + 1 + nodes f) w h.2.2]
    rfl
  | .either f g, k, w, h => by
    rw [constraints, holds_union, holds_union] at h
    rw [holds_orClauses.mp h.1,
        constraints_sound f (k + 1) w h.2.1,
        constraints_sound g (k + 1 + nodes f) w h.2.2]
    rfl

private theorem nodes_pos : ∀ f : BF, 0 < nodes f
  | .var _ | .const _ => by simp [nodes]
  | .neg f => by simp [nodes]
  | .both f g | .either f g => by simp [nodes]

private theorem holds_congr {D : CNF} {w₁ w₂ : Nat → Bool}
    (h : ∀ c ∈ D, ∀ l ∈ c, w₁ l.1 = w₂ l.1) :
    Holds w₁ D → Holds w₂ D := by
  intro h1 c hc
  rcases h1 c hc with ⟨l, hlc, hvl⟩
  exact ⟨l, hlc, (h c hc l hlc).symm.trans hvl⟩

private theorem constraints_vars_bound :
    ∀ (f : BF) (k : Nat) (c : Clause), c ∈ constraints f k →
      ∀ l ∈ c, l.1 % 2 = 0 ∨ ∃ j, l.1 = gate j ∧ k ≤ j ∧ j < k + nodes f
  | .var i, k, c, hc, l, hl => by
    simp only [constraints, copyClauses, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Or.inr ⟨k, rfl, le_refl _, by simp [nodes]⟩
      · exact Or.inl (by omega)
  | .const b, k, c, hc, l, hl => by
    simp only [constraints, Finset.mem_singleton] at hc
    subst hc
    rw [Finset.mem_singleton] at hl
    subst hl
    exact Or.inr ⟨k, rfl, le_refl _, by simp [nodes]⟩
  | .neg f, k, c, hc, l, hl => by
    simp only [constraints, Finset.mem_union] at hc
    rcases hc with h1 | h2
    · simp only [notClauses, Finset.mem_insert, Finset.mem_singleton] at h1
      have hpos := nodes_pos f
      rcases h1 with rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1, rfl, by omega, by dsimp only [nodes]; omega⟩
    · rcases constraints_vars_bound f (k + 1) c h2 l hl with heven | ⟨j, hj, hlo, hhi⟩
      · exact Or.inl heven
      · exact Or.inr ⟨j, hj, by omega, by dsimp only [nodes]; omega⟩
  | .both f g, k, c, hc, l, hl => by
    simp only [constraints, Finset.mem_union] at hc
    have hpf := nodes_pos f
    have hpg := nodes_pos g
    rcases hc with h1 | h2 | h3
    · simp only [andClauses, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1, rfl, by omega, by dsimp only [nodes]; omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1 + nodes f, rfl, by omega, by dsimp only [nodes]; omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1, rfl, by omega, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1 + nodes f, rfl, by omega, by dsimp only [nodes]; omega⟩
    · rcases constraints_vars_bound f (k + 1) c h2 l hl with heven | ⟨j, hj, hlo, hhi⟩
      · exact Or.inl heven
      · exact Or.inr ⟨j, hj, by omega, by dsimp only [nodes]; omega⟩
    · rcases constraints_vars_bound g (k + 1 + nodes f) c h3 l hl with heven | ⟨j, hj, hlo, hhi⟩
      · exact Or.inl heven
      · exact Or.inr ⟨j, hj, by omega, by dsimp only [nodes]; omega⟩
  | .either f g, k, c, hc, l, hl => by
    simp only [constraints, Finset.mem_union] at hc
    have hpf := nodes_pos f
    have hpg := nodes_pos g
    rcases hc with h1 | h2 | h3
    · simp only [orClauses, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1, rfl, by omega, by dsimp only [nodes]; omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1 + nodes f, rfl, by omega, by dsimp only [nodes]; omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact Or.inr ⟨k, rfl, le_refl _, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1, rfl, by omega, by dsimp only [nodes]; omega⟩
        · exact Or.inr ⟨k + 1 + nodes f, rfl, by omega, by dsimp only [nodes]; omega⟩
    · rcases constraints_vars_bound f (k + 1) c h2 l hl with heven | ⟨j, hj, hlo, hhi⟩
      · exact Or.inl heven
      · exact Or.inr ⟨j, hj, by omega, by dsimp only [nodes]; omega⟩
    · rcases constraints_vars_bound g (k + 1 + nodes f) c h3 l hl with heven | ⟨j, hj, hlo, hhi⟩
      · exact Or.inl heven
      · exact Or.inr ⟨j, hj, by omega, by dsimp only [nodes]; omega⟩

private theorem constraints_exists (v : Nat → Bool) :
    ∀ (f : BF) (k : Nat),
      ∃ w : Nat → Bool, (∀ i, w (2 * i) = v i) ∧
        w (gate k) = f.val v ∧ Holds w (constraints f k)
  | .var i, k => by
    let w : Nat → Bool := fun n => if n % 2 = 0 then v (n / 2) else v i
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j; simp [w]
    · simp [w, gate, BF.val]
    · rw [constraints, holds_copyClauses]
      simp [w, gate]
  | .const b, k => by
    let w : Nat → Bool := fun n => if n % 2 = 0 then v (n / 2) else b
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j; simp [w]
    · simp [w, gate, BF.val]
    · intro c hc
      simp only [constraints, Finset.mem_singleton] at hc
      subst hc
      exact ⟨(gate k, b), by simp, by simp [w, gate]⟩
  | .neg f, k => by
    rcases constraints_exists v f (k + 1) with ⟨wf, hfev, hfval, hfholds⟩
    let w : Nat → Bool := fun n => if n = gate k then !(f.val v) else wf n
    have hwev : ∀ i, w (2 * i) = v i := by
      intro i
      have hne : 2 * i ≠ gate k := by unfold gate; omega
      simp [w, hne, hfev]
    have hw_k : w (gate k) = !(f.val v) := by simp [w]
    have hw_k1 : w (gate (k + 1)) = f.val v := by
      have hne : gate (k + 1) ≠ gate k := by unfold gate; omega
      simp [w, hne, hfval]
    have hwf : Holds w (constraints f (k + 1)) := by
      apply holds_congr _ hfholds
      intro c hc l hl
      rcases constraints_vars_bound f (k + 1) c hc l hl with heven | ⟨j, hj, hlo, _⟩
      · have hne : l.1 ≠ gate k := by unfold gate; omega
        simp [w, hne]
      · have hne : l.1 ≠ gate k := by rw [hj]; unfold gate; omega
        simp [w, hne]
    refine ⟨w, hwev, hw_k, ?_⟩
    rw [constraints, holds_union]
    exact ⟨holds_notClauses.mpr (by rw [hw_k, hw_k1]), hwf⟩
  | .both f g, k => by
    let r := k + 1 + nodes f
    rcases constraints_exists v f (k + 1) with ⟨wf, hfev, hfval, hfholds⟩
    rcases constraints_exists v g r with ⟨wg, hgev, hgval, hgholds⟩
    let w : Nat → Bool := fun n =>
      if n = gate k then (f.val v && g.val v)
      else if n < gate r then wf n else wg n
    have hwev : ∀ i, w (2 * i) = v i := by
      intro i
      have hne : 2 * i ≠ gate k := by unfold gate; omega
      by_cases hlt : 2 * i < gate r
      · simp [w, hne, hlt, hfev]
      · simp [w, hne, hlt, hgev]
    have hpf := nodes_pos f
    have hw_k : w (gate k) = (f.val v && g.val v) := by simp [w]
    have hw_k1 : w (gate (k + 1)) = f.val v := by
      have hne : gate (k + 1) ≠ gate k := by unfold gate; omega
      have hlt : gate (k + 1) < gate r := by unfold gate; dsimp [r]; omega
      simp [w, hne, hlt, hfval]
    have hw_r : w (gate r) = g.val v := by
      have hne : gate r ≠ gate k := by unfold gate; dsimp [r]; omega
      simp [w, hne, hgval]
    have hwf : Holds w (constraints f (k + 1)) := by
      apply holds_congr _ hfholds
      intro c hc l hl
      rcases constraints_vars_bound f (k + 1) c hc l hl with heven | ⟨j, hj, hlo, hhi⟩
      · have h2 : l.1 = 2 * (l.1 / 2) := by omega
        rw [h2, hfev, hwev]
      · have hne : l.1 ≠ gate k := by rw [hj]; unfold gate; omega
        have hlt : l.1 < gate r := by rw [hj]; unfold gate; dsimp [r]; omega
        simp [w, hne, hlt]
    have hwg : Holds w (constraints g r) := by
      apply holds_congr _ hgholds
      intro c hc l hl
      rcases constraints_vars_bound g r c hc l hl with heven | ⟨j, hj, hlo, _⟩
      · have h2 : l.1 = 2 * (l.1 / 2) := by omega
        rw [h2, hgev, hwev]
      · have hne : l.1 ≠ gate k := by rw [hj]; unfold gate; dsimp [r]; omega
        have hnlt : ¬ l.1 < gate r := by rw [hj]; unfold gate; omega
        simp [w, hne, hnlt]
    refine ⟨w, hwev, hw_k, ?_⟩
    rw [constraints, holds_union, holds_union]
    exact ⟨holds_andClauses.mpr (by rw [hw_k, hw_k1, hw_r]), hwf, hwg⟩
  | .either f g, k => by
    let r := k + 1 + nodes f
    rcases constraints_exists v f (k + 1) with ⟨wf, hfev, hfval, hfholds⟩
    rcases constraints_exists v g r with ⟨wg, hgev, hgval, hgholds⟩
    let w : Nat → Bool := fun n =>
      if n = gate k then (f.val v || g.val v)
      else if n < gate r then wf n else wg n
    have hwev : ∀ i, w (2 * i) = v i := by
      intro i
      have hne : 2 * i ≠ gate k := by unfold gate; omega
      by_cases hlt : 2 * i < gate r
      · simp [w, hne, hlt, hfev]
      · simp [w, hne, hlt, hgev]
    have hpf := nodes_pos f
    have hw_k : w (gate k) = (f.val v || g.val v) := by simp [w]
    have hw_k1 : w (gate (k + 1)) = f.val v := by
      have hne : gate (k + 1) ≠ gate k := by unfold gate; omega
      have hlt : gate (k + 1) < gate r := by unfold gate; dsimp [r]; omega
      simp [w, hne, hlt, hfval]
    have hw_r : w (gate r) = g.val v := by
      have hne : gate r ≠ gate k := by unfold gate; dsimp [r]; omega
      simp [w, hne, hgval]
    have hwf : Holds w (constraints f (k + 1)) := by
      apply holds_congr _ hfholds
      intro c hc l hl
      rcases constraints_vars_bound f (k + 1) c hc l hl with heven | ⟨j, hj, hlo, hhi⟩
      · have h2 : l.1 = 2 * (l.1 / 2) := by omega
        rw [h2, hfev, hwev]
      · have hne : l.1 ≠ gate k := by rw [hj]; unfold gate; omega
        have hlt : l.1 < gate r := by rw [hj]; unfold gate; dsimp [r]; omega
        simp [w, hne, hlt]
    have hwg : Holds w (constraints g r) := by
      apply holds_congr _ hgholds
      intro c hc l hl
      rcases constraints_vars_bound g r c hc l hl with heven | ⟨j, hj, hlo, _⟩
      · have h2 : l.1 = 2 * (l.1 / 2) := by omega
        rw [h2, hgev, hwev]
      · have hne : l.1 ≠ gate k := by rw [hj]; unfold gate; dsimp [r]; omega
        have hnlt : ¬ l.1 < gate r := by rw [hj]; unfold gate; omega
        simp [w, hne, hnlt]
    refine ⟨w, hwev, hw_k, ?_⟩
    rw [constraints, holds_union, holds_union]
    exact ⟨holds_orClauses.mpr (by rw [hw_k, hw_k1, hw_r]), hwf, hwg⟩

private theorem card_pair_le_three {α : Type} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 3 := by
  calc ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp
    _ ≤ 3 := by omega

private theorem card_triple_le_three {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  calc ({a, b, c} : Finset α).card ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({c} : Finset α).card + 1) + 1 := by
        have := Finset.card_insert_le b ({c} : Finset α); omega
    _ = 3 := by simp

private theorem constraints_clause_card :
    ∀ (f : BF) (k : Nat) (c : Clause), c ∈ constraints f k → c.card ≤ 3
  | .var i, k, c, hc => by
    simp only [constraints, copyClauses, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact card_pair_le_three _ _
  | .const b, k, c, hc => by
    simp only [constraints, Finset.mem_singleton] at hc
    subst hc; simp
  | .neg f, k, c, hc => by
    simp only [constraints, Finset.mem_union] at hc
    rcases hc with h1 | h2
    · simp only [notClauses, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl <;> exact card_pair_le_three _ _
    · exact constraints_clause_card f (k + 1) c h2
  | .both f g, k, c, hc => by
    simp only [constraints, Finset.mem_union] at hc
    rcases hc with h1 | h2 | h3
    · simp only [andClauses, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact card_pair_le_three _ _
      · exact card_pair_le_three _ _
      · exact card_triple_le_three _ _ _
    · exact constraints_clause_card f (k + 1) c h2
    · exact constraints_clause_card g (k + 1 + nodes f) c h3
  | .either f g, k, c, hc => by
    simp only [constraints, Finset.mem_union] at hc
    rcases hc with h1 | h2 | h3
    · simp only [orClauses, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact card_pair_le_three _ _
      · exact card_pair_le_three _ _
      · exact card_triple_le_three _ _ _
    · exact constraints_clause_card f (k + 1) c h2
    · exact constraints_clause_card g (k + 1 + nodes f) c h3

private theorem constraints_card_le :
    ∀ (f : BF) (k : Nat), (constraints f k).card ≤ 3 * nodes f
  | .var i, k => by
    simp only [constraints, copyClauses, nodes]
    exact le_trans (card_pair_le_three _ _) (by omega)
  | .const b, k => by
    simp [constraints, nodes]
  | .neg f, k => by
    have h1 : (notClauses (gate k) (gate (k + 1))).card ≤ 3 := card_pair_le_three _ _
    have h2 : (constraints f (k + 1)).card ≤ 3 * nodes f := constraints_card_le f (k + 1)
    have hu := Finset.card_union_le (notClauses (gate k) (gate (k + 1))) (constraints f (k + 1))
    simp only [constraints, nodes]
    omega
  | .both f g, k => by
    have h1 : (andClauses (gate k) (gate (k + 1)) (gate (k + 1 + nodes f))).card ≤ 3 :=
      card_triple_le_three _ _ _
    have h2 : (constraints f (k + 1)).card ≤ 3 * nodes f := constraints_card_le f (k + 1)
    have h3 : (constraints g (k + 1 + nodes f)).card ≤ 3 * nodes g :=
      constraints_card_le g (k + 1 + nodes f)
    have hu1 := Finset.card_union_le
      (andClauses (gate k) (gate (k + 1)) (gate (k + 1 + nodes f)))
      (constraints f (k + 1) ∪ constraints g (k + 1 + nodes f))
    have hu2 := Finset.card_union_le (constraints f (k + 1)) (constraints g (k + 1 + nodes f))
    simp only [constraints, nodes]
    omega
  | .either f g, k => by
    have h1 : (orClauses (gate k) (gate (k + 1)) (gate (k + 1 + nodes f))).card ≤ 3 :=
      card_triple_le_three _ _ _
    have h2 : (constraints f (k + 1)).card ≤ 3 * nodes f := constraints_card_le f (k + 1)
    have h3 : (constraints g (k + 1 + nodes f)).card ≤ 3 * nodes g :=
      constraints_card_le g (k + 1 + nodes f)
    have hu1 := Finset.card_union_le
      (orClauses (gate k) (gate (k + 1)) (gate (k + 1 + nodes f)))
      (constraints f (k + 1) ∪ constraints g (k + 1 + nodes f))
    have hu2 := Finset.card_union_le (constraints f (k + 1)) (constraints g (k + 1 + nodes f))
    simp only [constraints, nodes]
    omega

theorem solution (f : BF) :
    (∀ v : Nat → Bool, f.val v = true ↔
      ∃ w : Nat → Bool, (∀ i, w (2 * i) = v i) ∧ Holds w (tseitin f)) ∧
    (∀ c ∈ tseitin f, c.card ≤ 3) ∧
    (tseitin f).card ≤ 3 * nodes f + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      rcases constraints_exists v f 0 with ⟨w, hwev, hw0, hwholds⟩
      refine ⟨w, hwev, ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact ⟨(gate 0, true), by simp, hw0.trans hv⟩
      · exact hwholds c hc'
    · rintro ⟨w, hwev, hw⟩
      have hroot := hw {(gate 0, true)} (Finset.mem_insert_self _ _)
      rcases hroot with ⟨l, hl, hvl⟩
      rw [Finset.mem_singleton] at hl
      subst hl
      have hcon : Holds w (constraints f 0) :=
        fun c hc => hw c (Finset.mem_insert_of_mem hc)
      have hval := constraints_sound f 0 w hcon
      have hfun : (fun i => w (2 * i)) = v := funext hwev
      rw [hfun] at hval
      exact hval.symm.trans hvl
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · simp
    · exact constraints_clause_card f 0 c hc'
  · have h1 := Finset.card_insert_le ({(gate 0, true)} : Clause) (constraints f 0)
    have h2 := constraints_card_le f 0
    unfold tseitin
    omega
