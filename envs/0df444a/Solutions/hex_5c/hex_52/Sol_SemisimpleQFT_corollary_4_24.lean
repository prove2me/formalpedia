-- Prove2me | solution 1 for SemisimpleQFT.corollary_4_24
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T15:33:25.846561+00:00
-- url     : https://prove2.me/submissions/f447d224-cdd9-407c-8b51-e7f7c690c8f8

import Definitions.hex_87.hex_dc.Def_SemisimpleQFT_Diagram

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

/-- The map collapsing the middle row of a stack onto the top row. -/
def dis5c_f {n : ℕ} (p : Fin 3 × Fin n) : Vertex n := (decide (p.1 = 2), p.2)

lemma dis5c_f_outer {n : ℕ} (x : Vertex n) : dis5c_f (outer x) = x := by
  obtain ⟨b, i⟩ := x
  cases b <;> rfl

lemma dis5c_f_lower {n : ℕ} (x : Vertex n) : dis5c_f (lower x) = x := by
  obtain ⟨b, i⟩ := x
  cases b <;> rfl

lemma dis5c_f_upper {n : ℕ} (x : Vertex n) : dis5c_f (upper x) = (false, x.2) := by
  obtain ⟨b, i⟩ := x
  cases b <;> rfl

lemma dis5c_outer_lower {n : ℕ} (B : Diagram n) (x : Vertex n) :
    Relation.EqvGen (stackRel (one n) B) (outer x) (lower x) := by
  obtain ⟨b, i⟩ := x
  cases b
  · apply Relation.EqvGen.rel
    left
    exact ⟨(false, i), (true, i), rfl, rfl, rfl⟩
  · exact Relation.EqvGen.refl _

lemma dis5c_comp_one {n : ℕ} (B : Diagram n) : comp (one n) B = B := by
  apply Setoid.ext
  intro x y
  show Relation.EqvGen (stackRel (one n) B) (outer x) (outer y) ↔ B x y
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen (stackRel (one n) B) a b → B (dis5c_f a) (dis5c_f b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        rcases hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
        · rw [dis5c_f_upper, dis5c_f_upper]
          have : u.2 = v.2 := huv
          rw [this]
        · rw [dis5c_f_lower, dis5c_f_lower]
          exact huv
      | refl a => exact Setoid.refl' B _
      | symm a b _ ih => exact Setoid.symm' B ih
      | trans a b c _ _ ih1 ih2 => exact Setoid.trans' B ih1 ih2
    have := key _ _ h
    rwa [dis5c_f_outer, dis5c_f_outer] at this
  · intro hxy
    exact Relation.EqvGen.trans _ _ _ (dis5c_outer_lower B x)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨x, y, rfl, rfl, hxy⟩))
        (Relation.EqvGen.symm _ _ (dis5c_outer_lower B y)))

lemma dis5c_loops_one {n : ℕ} (B : Diagram n) : loops (one n) B = 0 := by
  unfold loops
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | h a =>
    have ha : a.1 = 1 := hc a rfl
    have h0 : ((0 : Fin 3), a.2).1 = 1 := by
      apply hc
      apply Quotient.sound
      show Relation.EqvGen (stackRel (one n) B) ((0 : Fin 3), a.2) a
      apply Relation.EqvGen.rel
      left
      refine ⟨(false, a.2), (true, a.2), rfl, ?_, rfl⟩
      obtain ⟨a1, a2⟩ := a
      simp only at ha
      subst ha
      rfl
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    exact h01 h0

lemma dis5c_leftMul_one {n : ℕ} (d : ℕ) : leftMul d (one n) = 1 := by
  ext C B
  simp only [leftMul, Matrix.of_apply, dis5c_comp_one, dis5c_loops_one, pow_zero, Matrix.one_apply]
  by_cases h : B = C
  · subst h; simp
  · simp [h, Ne.symm h]

lemma dis5c_walled (D : Diagram 1) (hD : D ∈ walledSet 0 1) : D = one 1 := by
  obtain ⟨hB, -⟩ := hD
  obtain ⟨w, hw, hwu⟩ := hB (false, 0)
  have hD0 : D (false, 0) (true, 0) := by
    have hw' : w = (true, 0) := by
      obtain ⟨b, i⟩ := w
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      cases b
      · exact absurd rfl hw
      · rfl
    subst hw'
    exact (hwu _).2 (Or.inr rfl)
  apply Setoid.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  constructor
  · intro _
    rfl
  · intro _
    cases a <;> cases b
    · exact Setoid.refl' D _
    · exact hD0
    · exact Setoid.symm' D hD0
    · exact Setoid.refl' D _

lemma dis5c_diag_one (D : walledSet 0 1) : diag (walledSet 0 1) 0 D = 1 := by
  apply Subtype.ext
  show leftMul 0 D.1 = 1
  rw [dis5c_walled D.1 D.2, dis5c_leftMul_one]

lemma dis5c_alg_bot : diagramAlgebra (walledSet 0 1) 0 = ⊥ := by
  apply le_antisymm _ bot_le
  apply Algebra.adjoin_le
  rintro _ ⟨D, hD, rfl⟩
  rw [dis5c_walled D hD, dis5c_leftMul_one]
  exact Subalgebra.one_mem _

instance dis5c_nonempty : Nonempty (Diagram 1) := ⟨one 1⟩

noncomputable def dis5c_equiv : diagramAlgebra (walledSet 0 1) 0 ≃ₐ[ℂ] Matrix Unit Unit ℂ :=
  ((Subalgebra.equivOfEq _ _ dis5c_alg_bot).trans (Algebra.botEquiv ℂ _)).trans
    Matrix.uniqueAlgEquiv.symm

noncomputable def dis5c_F : FourierData (diagramAlgebra (walledSet 0 1) 0) Unit Unit where
  lab := id
  rep := dis5c_equiv.toAlgHom
  lab_surjective := Function.surjective_id
  rep_block := by
    intro a i j h
    exact absurd (Subsingleton.elim _ _) h
  rep_injective := dis5c_equiv.injective
  rep_surjective := by
    intro M _
    exact ⟨dis5c_equiv.symm M, dis5c_equiv.apply_symm_apply M⟩

lemma dis5c_orth : IsOrthogonalForm dis5c_F := by
  intro D hD
  rw [dis5c_diag_one, dis5c_diag_one, map_one, Matrix.conjTranspose_one]

lemma dis5c_std : IsStdFamily 1 0 (walledSet 0 1) :=
  Or.inr (Or.inr (Or.inr ⟨0, Nat.zero_le _, rfl, by norm_num⟩))

theorem solution : ¬ (∃ C : ℝ, ∀ (n d : ℕ) (S : Set (Diagram n)) (Λ J : Type) [Fintype J] [DecidableEq J]
      (F : FourierData (diagramAlgebra S d) Λ J),
      IsStdFamily n d S → IsOrthogonalForm F →
      (Nat.card S : ℝ) / Real.sqrt (d : ℝ) ≤ 1 / 2 →
      ∀ i j : J, F.lab i = F.lab j →
        |(diagBasis S d).norm (F.E i j) ^ 2 * ((d : ℝ) ^ n / (schurMult F i : ℝ)) - 1| ≤
            C * (Nat.card S : ℝ) / Real.sqrt (d : ℝ) ∧
        |(diagBasis S d).norm (F.E i j) * Real.sqrt ((d : ℝ) ^ n / (schurMult F i : ℝ)) - 1| ≤
            C * (Nat.card S : ℝ) / Real.sqrt (d : ℝ)) := by
  rintro ⟨C, H⟩
  have h := (H 1 0 (walledSet 0 1) Unit Unit dis5c_F dis5c_std dis5c_orth
    (by simp) () () rfl).1
  simp at h
  norm_num at h
