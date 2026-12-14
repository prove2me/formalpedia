-- Prove2me | solution 1 for FoxmanQFT.eq_4_18
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:56:07.264468+00:00
-- url     : https://prove2.me/submissions/1c826a7e-c9bc-4f86-9dcc-0c378210e705

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

open FoxmanQFT
open SemisimpleQFT

namespace P2M_70f1e84a

open SemisimpleQFT

variable {n : ℕ}

/-- Projection of the vertices of a stack to the vertices of a diagram: row `0` goes to the top
row, rows `1` and `2` go to the bottom row. -/
def proj (a : Fin 3 × Fin n) : Vertex n := (if a.1 = 0 then false else true, a.2)

lemma proj_upper (u : Vertex n) : proj (upper u) = u := by
  obtain ⟨b, i⟩ := u
  cases b <;> simp [proj, upper]

lemma proj_lower (u : Vertex n) : proj (lower u) = (true, u.2) := by
  obtain ⟨b, i⟩ := u
  cases b <;> simp [proj, lower]

lemma proj_outer (u : Vertex n) : proj (outer u) = u := by
  obtain ⟨b, i⟩ := u
  cases b <;> simp [proj, outer]

lemma stackRel_one_proj (D : Diagram n) {a b : Fin 3 × Fin n}
    (h : stackRel D (one n) a b) : D (proj a) (proj b) := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · rw [proj_upper, proj_upper]; exact huv
  · rw [proj_lower, proj_lower]
    have : u.2 = v.2 := huv
    rw [this]

lemma stack_one_proj (D : Diagram n) {a b : Fin 3 × Fin n}
    (h : stack D (one n) a b) : D (proj a) (proj b) := by
  change Relation.EqvGen (stackRel D (one n)) a b at h
  induction h with
  | rel x y hxy => exact stackRel_one_proj D hxy
  | refl x => exact D.refl _
  | symm x y _ ih => exact D.symm ih
  | trans x y z _ _ ih1 ih2 => exact D.trans ih1 ih2

lemma upper_outer (D : Diagram n) (u : Vertex n) : stack D (one n) (upper u) (outer u) := by
  obtain ⟨b, i⟩ := u
  cases b
  · exact Relation.EqvGen.refl _
  · apply Relation.EqvGen.rel
    right
    exact ⟨(false, i), (true, i), by simp [lower, upper], by simp [lower, outer], rfl⟩

lemma comp_one (D : Diagram n) : comp D (one n) = D := by
  ext u v
  rw [comp, Setoid.comap_rel]
  constructor
  · intro h
    have := stack_one_proj D h
    rwa [proj_outer, proj_outer] at this
  · intro h
    have h1 := upper_outer D u
    have h2 := upper_outer D v
    have h3 : stack D (one n) (upper u) (upper v) :=
      Relation.EqvGen.rel _ _ (Or.inl ⟨u, v, rfl, rfl, h⟩)
    exact (stack D (one n)).trans ((stack D (one n)).symm h1) ((stack D (one n)).trans h3 h2)

lemma loops_one (D : Diagram n) : loops D (one n) = 0 := by
  rw [loops, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | h a =>
    have ha := hc a rfl
    have hmk : Quotient.mk (stack D (one n)) (2, a.2) = Quotient.mk (stack D (one n)) a := by
      apply Quotient.sound
      apply Relation.EqvGen.symm
      apply Relation.EqvGen.rel
      right
      refine ⟨(false, a.2), (true, a.2), ?_, ?_, rfl⟩
      · exact Prod.ext (by simp [lower, ha]) rfl
      · simp [lower]
    have := hc (2, a.2) hmk
    simp at this

lemma leftMul_one_apply (d : ℕ) (D E : Diagram n) :
    leftMul d D E (one n) = if D = E then 1 else 0 := by
  simp [leftMul, comp_one, loops_one]

lemma schur_smul_leftMul (d : ℕ) (c : ℂ) (D : Diagram n) :
    schur d (c • leftMul d D) = c • schurDiagram d D := by
  unfold schur
  simp only [Matrix.smul_apply, leftMul_one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

lemma card_labels (d : ℕ) (D : Diagram n) :
    Nat.card {p : (Fin n → Fin d) × (Fin n → Fin d) // ∀ u v : Vertex n, D u v →
        (if u.1 then p.2 u.2 else p.1 u.2) = (if v.1 then p.2 v.2 else p.1 v.2)} =
      d ^ cc D := by
  have e : {p : (Fin n → Fin d) × (Fin n → Fin d) // ∀ u v : Vertex n, D u v →
        (if u.1 then p.2 u.2 else p.1 u.2) = (if v.1 then p.2 v.2 else p.1 v.2)} ≃
      (Quotient D → Fin d) :=
    { toFun := fun p => Quotient.lift (fun u : Vertex n => if u.1 then p.1.2 u.2 else p.1.1 u.2)
          (fun u v h => p.2 u v h)
      invFun := fun g => ⟨(fun i => g (Quotient.mk D (false, i)),
          fun i => g (Quotient.mk D (true, i))), by
          intro u v h
          obtain ⟨b, i⟩ := u
          obtain ⟨b', j⟩ := v
          have : Quotient.mk D (b, i) = Quotient.mk D (b', j) := Quotient.sound h
          cases b <;> cases b' <;> simpa using congrArg g this⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, hp⟩
        rfl
      right_inv := by
        intro g
        funext q
        induction q using Quotient.inductionOn with
        | h u => obtain ⟨b, i⟩ := u; cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin, cc]

lemma trace_schurDiagram (d : ℕ) (D : Diagram n) :
    Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d D) = ((d ^ cc D : ℕ) : ℂ) := by
  classical
  rw [← card_labels d D]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    schurDiagram, Matrix.of_apply]
  have hterm : ∀ (P : Prop) [Decidable P],
      star (if P then (1 : ℂ) else 0) * (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end P2M_70f1e84a

theorem solution {n d : ℕ} {S : Set (Diagram n)} (hS : IsStdFamily n d S) (D : S) :
    schurInner d ((diagBasis S d).vec D).1 ((diagBasis S d).vec D).1 = (d : ℂ) ^ n := by
  have hvec : ((diagBasis S d).vec D).1 = ((scale d D.1 : ℝ) : ℂ) • leftMul d D.1 := rfl
  rw [hvec, schurInner, P2M_70f1e84a.schur_smul_leftMul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    P2M_70f1e84a.trace_schurDiagram]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  have key : scale d D.1 * (scale d D.1 * ((d ^ cc D.1 : ℕ) : ℝ)) = (d : ℝ) ^ n := by
    have hsc : scale d D.1 = (d : ℝ) ^ (((n : ℝ) - (cc D.1 : ℝ)) / 2) := rfl
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · subst hd0
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · subst hn0
        have hcc : cc D.1 = 0 := by
          rw [cc]
          have : IsEmpty (Quotient D.1) :=
            ⟨fun q => Quotient.inductionOn q (fun a => isEmptyElim a)⟩
          exact Nat.card_of_isEmpty
        rw [hsc, hcc]
        simp
      · have hcc : 0 < cc D.1 := by
          rw [cc]
          have : Nonempty (Quotient D.1) := ⟨Quotient.mk _ (false, ⟨0, hn⟩)⟩
          exact Nat.card_pos
        simp [hcc.ne', hn.ne']
    · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      rw [hsc, ← mul_assoc, ← Real.rpow_add hd']
      push_cast
      rw [← Real.rpow_natCast (d : ℝ) (cc D.1), ← Real.rpow_natCast (d : ℝ) n,
        ← Real.rpow_add hd']
      congr 1
      ring
  exact_mod_cast key
