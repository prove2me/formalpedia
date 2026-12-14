-- Prove2me | solution 1 for FoxmanQFT.example_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:22:33.206341+00:00
-- url     : https://prove2.me/submissions/742d0786-2f7f-46ca-933d-3281a70186d7

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

open FoxmanQFT
open SemisimpleQFT

namespace P2M_a2a24b35

open scoped ComplexConjugate

/-! ### The two partition diagrams with one column -/

abbrev vt : Vertex 1 := (false, 0)
abbrev vb : Vertex 1 := (true, 0)

lemma vertex_cases (v : Vertex 1) : v = vt ∨ v = vb := by
  rcases v with ⟨b, i⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  cases b
  · left; rfl
  · right; rfl

lemma vt_ne_vb : vt ≠ vb := by decide

lemma one_rel (u v : Vertex 1) : (one 1) u v := by
  show u.2 = v.2
  exact Subsingleton.elim _ _

lemma P_rel_iff (u v : Vertex 1) : (pointGen 1 1) u v ↔ u = v := by
  rw [pointGen, Setoid.ker_def]
  rcases vertex_cases u with rfl | rfl <;> rcases vertex_cases v with rfl | rfl <;>
    simp [col, vt, vb]

lemma one_ne_P : one 1 ≠ pointGen 1 1 := by
  intro h
  have h1 : (one 1) vt vb := one_rel vt vb
  rw [h, P_rel_iff] at h1
  exact vt_ne_vb h1

lemma eq_one_of_rel {D : Diagram 1} (h : D vt vb) : D = one 1 := by
  apply Setoid.ext
  intro u v
  simp only [one_rel, iff_true]
  rcases vertex_cases u with rfl | rfl <;> rcases vertex_cases v with rfl | rfl
  · exact D.refl' _
  · exact h
  · exact D.symm' h
  · exact D.refl' _

lemma eq_P_of_not_rel {D : Diagram 1} (h : ¬ D vt vb) : D = pointGen 1 1 := by
  apply Setoid.ext
  intro u v
  rw [P_rel_iff]
  constructor
  · intro huv
    rcases vertex_cases u with rfl | rfl <;> rcases vertex_cases v with rfl | rfl
    · rfl
    · exact absurd huv h
    · exact absurd (D.symm' huv) h
    · rfl
  · rintro rfl
    exact D.refl' _

lemma diag_cases (D : Diagram 1) : D = one 1 ∨ D = pointGen 1 1 := by
  by_cases h : D vt vb
  · exact Or.inl (eq_one_of_rel h)
  · exact Or.inr (eq_P_of_not_rel h)

/-! ### Products of diagrams -/

lemma stack_inv {D B : Diagram 1} (f : Fin 3 × Fin 1 → Prop)
    (hf : ∀ x y, stackRel D B x y → (f x ↔ f y)) {x y : Fin 3 × Fin 1}
    (h : (stack D B) x y) : (f x ↔ f y) := by
  change Relation.EqvGen (stackRel D B) x y at h
  induction h with
  | rel a b hab => exact hf a b hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma stack_upper {D B : Diagram 1} {u v : Vertex 1} (h : D u v) :
    (stack D B) (upper u) (upper v) := by
  show Relation.EqvGen (stackRel D B) (upper u) (upper v)
  exact Relation.EqvGen.rel _ _ (Or.inl ⟨u, v, rfl, rfl, h⟩)

lemma stack_lower {D B : Diagram 1} {u v : Vertex 1} (h : B u v) :
    (stack D B) (lower u) (lower v) := by
  show Relation.EqvGen (stackRel D B) (lower u) (lower v)
  exact Relation.EqvGen.rel _ _ (Or.inr ⟨u, v, rfl, rfl, h⟩)

lemma comp_rel (D B : Diagram 1) : (comp D B) vt vb ↔ (stack D B) (0, 0) (2, 0) := Iff.rfl

lemma comp_one_one : comp (one 1) (one 1) = one 1 := by
  apply eq_one_of_rel
  rw [comp_rel]
  show Relation.EqvGen (stackRel (one 1) (one 1)) (0, 0) (2, 0)
  exact Relation.EqvGen.trans _ (1, 0) _
    (Relation.EqvGen.rel _ _ (Or.inl ⟨vt, vb, rfl, rfl, one_rel vt vb⟩))
    (Relation.EqvGen.rel _ _ (Or.inr ⟨vt, vb, rfl, rfl, one_rel vt vb⟩))

lemma comp_one_P : comp (one 1) (pointGen 1 1) = pointGen 1 1 := by
  apply eq_P_of_not_rel
  rw [comp_rel]
  intro h
  have hf : ∀ x y : Fin 3 × Fin 1, stackRel (one 1) (pointGen 1 1) x y →
      (x.1 = 2 ↔ y.1 = 2) := by
    intro x y hxy
    rcases hxy with ⟨u, v, rfl, rfl, _⟩ | ⟨u, v, rfl, rfl, huv⟩
    · rcases vertex_cases u with rfl | rfl <;> rcases vertex_cases v with rfl | rfl <;>
        decide
    · rw [P_rel_iff] at huv
      subst huv
      exact Iff.rfl
  have key := stack_inv (fun x : Fin 3 × Fin 1 => x.1 = 2) hf h
  have h02 : ((0, 0) : Fin 3 × Fin 1).1 = 2 := key.mpr rfl
  exact absurd h02 (by decide)

lemma comp_one (B : Diagram 1) : comp (one 1) B = B := by
  rcases diag_cases B with rfl | rfl
  · exact comp_one_one
  · exact comp_one_P

lemma comp_P (B : Diagram 1) : comp (pointGen 1 1) B = pointGen 1 1 := by
  apply eq_P_of_not_rel
  rw [comp_rel]
  intro h
  have hf : ∀ x y : Fin 3 × Fin 1, stackRel (pointGen 1 1) B x y →
      (x.1 = 0 ↔ y.1 = 0) := by
    intro x y hxy
    rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, _⟩
    · rw [P_rel_iff] at huv
      subst huv
      exact Iff.rfl
    · rcases vertex_cases u with rfl | rfl <;> rcases vertex_cases v with rfl | rfl <;>
        decide
  have key := stack_inv (fun x : Fin 3 × Fin 1 => x.1 = 0) hf h
  have h20 : ((2, 0) : Fin 3 × Fin 1).1 = 0 := key.mp rfl
  exact absurd h20 (by decide)

lemma loops_eq_zero_of {D B : Diagram 1} (a : Fin 3 × Fin 1) (ha : a.1 ≠ 1)
    (h : (stack D B) a (1, 0)) : loops D B = 0 := by
  unfold loops
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  revert hc
  induction c using Quotient.inductionOn with
  | h x =>
    intro hc
    by_cases hx : x.1 = 1
    · have hx' : x = (1, 0) := Prod.ext hx (Subsingleton.elim _ _)
      subst hx'
      exact ha (hc a (Quotient.sound h))
    · exact hx (hc x rfl)

lemma loops_one (B : Diagram 1) : loops (one 1) B = 0 :=
  loops_eq_zero_of (0, 0) (by decide) (stack_upper (one_rel vt vb))

lemma loops_P_one : loops (pointGen 1 1) (one 1) = 0 :=
  loops_eq_zero_of (2, 0) (by decide) (stack_lower (one_rel vb vt))

lemma stack_P_P {x y : Fin 3 × Fin 1} (h : (stack (pointGen 1 1) (pointGen 1 1)) x y) :
    x = y := by
  have hf : ∀ a b : Fin 3 × Fin 1, stackRel (pointGen 1 1) (pointGen 1 1) a b →
      (a = y ↔ b = y) := by
    intro a b hab
    rcases hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · rw [P_rel_iff] at huv
      subst huv
      exact Iff.rfl
    · rw [P_rel_iff] at huv
      subst huv
      exact Iff.rfl
  exact (stack_inv (fun z : Fin 3 × Fin 1 => z = y) hf h).mpr rfl

lemma loops_P_P : loops (pointGen 1 1) (pointGen 1 1) = 1 := by
  unfold loops
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨Quotient.mk _ (1, 0), fun a ha => ?_⟩, ?_⟩
  · have := stack_P_P (Quotient.exact ha)
    rw [this]
  · rintro ⟨c, hc⟩
    apply Subtype.ext
    show c = Quotient.mk _ (1, 0)
    revert hc
    induction c using Quotient.inductionOn with
    | h x =>
      intro hc
      have hx : x = (1, 0) := Prod.ext (hc x rfl) (Subsingleton.elim _ _)
      rw [hx]

/-! ### The left regular matrices -/

variable {d : ℕ}

lemma leftMul_one : leftMul d (one 1) = 1 := by
  ext C B
  simp only [leftMul, Matrix.of_apply, comp_one, loops_one, pow_zero, Matrix.one_apply]
  by_cases h : C = B
  · subst h
    simp
  · simp [h, Ne.symm h]

lemma leftMul_P_apply (C B : Diagram 1) :
    leftMul d (pointGen 1 1) C B =
      if pointGen 1 1 = C then (d : ℂ) ^ loops (pointGen 1 1) B else 0 := by
  simp only [leftMul, Matrix.of_apply, comp_P]

lemma LP_II : leftMul d (pointGen 1 1) (one 1) (one 1) = 0 := by
  rw [leftMul_P_apply, ite_cond_eq_false _ _ (eq_false one_ne_P.symm)]

lemma LP_PI : leftMul d (pointGen 1 1) (pointGen 1 1) (one 1) = 1 := by
  rw [leftMul_P_apply, ite_cond_eq_true _ _ (eq_true (rfl : pointGen 1 1 = pointGen 1 1)),
    loops_P_one, pow_zero]

lemma sum_diag {M : Type*} [AddCommMonoid M] (f : Diagram 1 → M) :
    ∑ x, f x = f (one 1) + f (pointGen 1 1) :=
  Fintype.sum_eq_add (one 1) (pointGen 1 1) one_ne_P (fun x hx => by
    rcases diag_cases x with h | h
    · exact absurd h hx.1
    · exact absurd h hx.2)

lemma leftMul_P_mul :
    leftMul d (pointGen 1 1) * leftMul d (pointGen 1 1) = (d : ℂ) • leftMul d (pointGen 1 1) := by
  ext C B
  rw [Matrix.mul_apply, sum_diag, Matrix.smul_apply, smul_eq_mul]
  rw [leftMul_P_apply (C := one 1) (B := B), ite_cond_eq_false _ _ (eq_false one_ne_P.symm),
    mul_zero, zero_add, leftMul_P_apply (C := pointGen 1 1) (B := B),
    ite_cond_eq_true _ _ (eq_true (rfl : pointGen 1 1 = pointGen 1 1)),
    leftMul_P_apply (C := C) (B := B), leftMul_P_apply (C := C) (B := pointGen 1 1),
    loops_P_P, pow_one]
  by_cases hC : pointGen 1 1 = C
  · rw [ite_cond_eq_true _ _ (eq_true hC), ite_cond_eq_true _ _ (eq_true hC)]
  · rw [ite_cond_eq_false _ _ (eq_false hC), ite_cond_eq_false _ _ (eq_false hC), zero_mul,
      mul_zero]

/-! ### The algebra `P_1(d)` -/

abbrev sI : (partitionSet 1 : Set (Diagram 1)) := ⟨one 1, Set.mem_univ _⟩
abbrev sP : (partitionSet 1 : Set (Diagram 1)) := ⟨pointGen 1 1, Set.mem_univ _⟩

lemma eI_eq_one : diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ = 1 := by
  apply Subtype.ext
  show leftMul d (one 1) = 1
  exact leftMul_one

lemma eP_mul : diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ *
      diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ =
    (d : ℂ) • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ := by
  apply Subtype.ext
  show leftMul d (pointGen 1 1) * leftMul d (pointGen 1 1) = (d : ℂ) • leftMul d (pointGen 1 1)
  exact leftMul_P_mul

lemma span_mat {x : Matrix (Diagram 1) (Diagram 1) ℂ}
    (hx : x ∈ Algebra.adjoin ℂ (leftMul d '' partitionSet 1)) :
    ∃ α β : ℂ, x = α • (1 : Matrix (Diagram 1) (Diagram 1) ℂ) + β • leftMul d (pointGen 1 1) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨D, _, rfl⟩ := hx
    rcases diag_cases D with rfl | rfl
    · exact ⟨1, 0, by rw [leftMul_one, one_smul, zero_smul, add_zero]⟩
    · exact ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
  | algebraMap r =>
    exact ⟨r, 0, by rw [Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [add_smul, add_smul]; abel⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    refine ⟨a * a', a * b' + b * a' + b * b' * d, ?_⟩
    have hL := leftMul_P_mul (d := d)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hL]
    module

lemma span_A (a : diagramAlgebra (partitionSet 1) d) :
    ∃ α β : ℂ, a = α • (1 : diagramAlgebra (partitionSet 1) d) +
      β • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ := by
  obtain ⟨α, β, h⟩ := span_mat (d := d) a.2
  refine ⟨α, β, ?_⟩
  apply Subtype.ext
  first
  | exact h
  | (rw [h]; rfl)
  | (rw [h, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul, Subalgebra.coe_one]; rfl)

/-! ### The Fourier isomorphism -/

variable {Λ J : Type*} [Fintype J] [DecidableEq J]

lemma block_eq (F : FourierData (diagramAlgebra (partitionSet 1) d) Λ J) (N : Matrix J J ℂ)
    (hN : ∀ i j, F.lab i ≠ F.lab j → N i j = 0) :
    ∃ α β : ℂ, N = α • (1 : Matrix J J ℂ) +
      β • F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) := by
  obtain ⟨a, rfl⟩ := F.rep_surjective N hN
  obtain ⟨α, β, rfl⟩ := span_A a
  exact ⟨α, β, by rw [map_add, map_smul, map_smul, map_one]⟩

lemma comm_aux (M : Matrix J J ℂ) (a b c e : ℂ) :
    (a • (1 : Matrix J J ℂ) + b • M) * (c • 1 + e • M) =
      (c • 1 + e • M) * (a • 1 + b • M) := by
  have h : Commute (a • (1 : Matrix J J ℂ) + b • M) (c • 1 + e • M) := by
    apply Commute.add_left <;> apply Commute.add_right <;> apply Commute.smul_left <;>
      apply Commute.smul_right <;>
      first
      | exact Commute.one_left _
      | exact Commute.one_right _
      | exact Commute.refl _
  exact h.eq

theorem structure_lemma (hd : 0 < d) (F : FourierData (diagramAlgebra (partitionSet 1) d) Λ J) :
    ∃ iB iE : J, F.lab iB ≠ F.lab iE ∧ (∀ j : J, j = iB ∨ j = iE) ∧
      F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) iB iB = 0 ∧
      F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) iE iE = d ∧
      (∀ i j, i ≠ j → F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) i j = 0) := by
  obtain ⟨M, hM⟩ : ∃ M, F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) = M :=
    ⟨_, rfl⟩
  rw [hM]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hM2 : M * M = (d : ℂ) • M := by
    rw [← hM, ← map_mul, eP_mul, map_smul]
  have hblock : ∀ N : Matrix J J ℂ, (∀ i j, F.lab i ≠ F.lab j → N i j = 0) →
      ∃ α β : ℂ, N = α • (1 : Matrix J J ℂ) + β • M := by
    intro N hN
    obtain ⟨α, β, h⟩ := block_eq F N hN
    rw [hM] at h
    exact ⟨α, β, h⟩
  -- the labelling is injective
  have hlab : ∀ i j, F.lab i = F.lab j → i = j := by
    intro i j h
    by_contra hij
    obtain ⟨α, β, h1⟩ := hblock (Matrix.single i j 1) (F.single_block h)
    obtain ⟨α', β', h2⟩ := hblock (Matrix.single j j 1) (F.single_block rfl)
    have hc := comm_aux M α β α' β'
    rw [← h1, ← h2, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne (h := Ne.symm hij)] at hc
    have := congrFun (congrFun hc i) j
    rw [Matrix.single_apply_same, Matrix.zero_apply, mul_one] at this
    exact one_ne_zero this
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    rw [← hM]
    exact F.rep_block _ i j (fun h => hij (hlab i j h))
  have hdiag : ∀ i, M i i = 0 ∨ M i i = d := by
    intro i
    have hsum : (M * M) i i = M i i * M i i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_single i (fun k _ hki => by rw [hoff i k (Ne.symm hki), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h)
    have h := congrFun (congrFun hM2 i) i
    rw [hsum, Matrix.smul_apply, smul_eq_mul] at h
    have h' : M i i * (M i i - d) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  have hinj : ∀ j k, M j j = M k k → j = k := by
    intro j k hjk
    by_contra hne
    obtain ⟨α, β, h1⟩ := hblock (Matrix.single j j 1) (F.single_block rfl)
    have e1 := congrFun (congrFun h1 j) j
    have e2 := congrFun (congrFun h1 k) k
    rw [Matrix.single_apply_same, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one] at e1
    rw [Matrix.single_apply_of_ne (h := fun h : j = k ∧ j = k => hne h.1), Matrix.add_apply,
      Matrix.smul_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one] at e2
    rw [hjk, ← e2] at e1
    exact one_ne_zero e1
  have hP0 : diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ ≠ 0 := by
    intro h
    have := congrArg (fun x : diagramAlgebra (partitionSet 1) d =>
      (x : Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1)) h
    change leftMul d (pointGen 1 1) (pointGen 1 1) (one 1) = 0 at this
    rw [LP_PI] at this
    exact one_ne_zero this
  have hPd : diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ ≠
      (d : ℂ) • (1 : diagramAlgebra (partitionSet 1) d) := by
    intro h
    have := congrArg (fun x : diagramAlgebra (partitionSet 1) d =>
      (x : Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1)) h
    change leftMul d (pointGen 1 1) (one 1) (one 1) =
      ((d : ℂ) • (1 : Matrix (Diagram 1) (Diagram 1) ℂ)) (one 1) (one 1) at this
    rw [LP_II, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact hdC this.symm
  obtain ⟨iE, hiE⟩ : ∃ i, M i i = d := by
    by_contra h
    push_neg at h
    apply hP0
    apply F.rep_injective
    rw [map_zero, hM]
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases hdiag i with h0 | h0
      · rw [Matrix.zero_apply]; exact h0
      · exact absurd h0 (h i)
    · rw [Matrix.zero_apply]; exact hoff i j hij
  obtain ⟨iB, hiB⟩ : ∃ i, M i i = 0 := by
    by_contra h
    push_neg at h
    apply hPd
    apply F.rep_injective
    rw [map_smul, map_one, hM]
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases hdiag i with h0 | h0
      · exact absurd h0 (h i)
      · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; exact h0
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]; exact hoff i j hij
  have hne : iB ≠ iE := by
    intro h
    rw [h, hiE] at hiB
    exact hdC hiB
  refine ⟨iB, iE, fun h => hne (hlab _ _ h), fun j => ?_, hiB, hiE, hoff⟩
  rcases hdiag j with h0 | h0
  · exact Or.inl (hinj j iB (h0.trans hiB.symm))
  · exact Or.inr (hinj j iE (h0.trans hiE.symm))

/-! ### Coordinates, norms and inner products -/

lemma S_cases (x : (partitionSet 1 : Set (Diagram 1))) : x = sI ∨ x = sP := by
  rcases diag_cases x.1 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma sI_ne_sP : sI ≠ sP := fun h => one_ne_P (congrArg Subtype.val h)

lemma sum_S {M : Type*} [AddCommMonoid M] (f : (partitionSet 1 : Set (Diagram 1)) → M) :
    ∑ x, f x = f sI + f sP :=
  Fintype.sum_eq_add sI sP sI_ne_sP (fun x hx => by
    rcases S_cases x with h | h
    · exact absurd h hx.1
    · exact absurd h hx.2)

lemma norm_eq (x : diagramAlgebra (partitionSet 1) d) :
    (diagBasisUnscaled (partitionSet 1) d).norm x =
      Real.sqrt (‖(x : Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1)‖ ^ 2 +
        ‖(x : Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1)‖ ^ 2) := by
  unfold CompBasis.norm
  rw [sum_S]
  rfl

lemma inner_eq (x y : diagramAlgebra (partitionSet 1) d) :
    (diagBasisUnscaled (partitionSet 1) d).inner x y =
      conj ((x : Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1)) *
          (y : Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1) +
        conj ((x : Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1)) *
          (y : Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1) := by
  unfold CompBasis.inner
  rw [sum_S]
  rfl

lemma vI_I : ((diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ : diagramAlgebra (partitionSet 1) d) :
    Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1) = 1 := by
  show leftMul d (one 1) (one 1) (one 1) = 1
  rw [leftMul_one, Matrix.one_apply_eq]

lemma vI_P : ((diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ : diagramAlgebra (partitionSet 1) d) :
    Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1) = 0 := by
  show leftMul d (one 1) (pointGen 1 1) (one 1) = 0
  rw [leftMul_one, Matrix.one_apply_ne one_ne_P.symm]

lemma vP_I : ((diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ :
    diagramAlgebra (partitionSet 1) d) : Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1) = 0 :=
  LP_II

lemma vP_P : ((diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ :
    diagramAlgebra (partitionSet 1) d) : Matrix (Diagram 1) (Diagram 1) ℂ)
      (pointGen 1 1) (one 1) = 1 :=
  LP_PI

lemma sqrt_aux {r : ℝ} (hr : 0 < r) :
    Real.sqrt (1 + (1 / r) ^ 2) = Real.sqrt (r ^ 2 + 1) / r := by
  have h1 : (1:ℝ) + (1 / r) ^ 2 = (Real.sqrt (r ^ 2 + 1) / r) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), one_pow, add_div,
      div_self (pow_ne_zero 2 hr.ne')]
  rw [h1, Real.sqrt_sq (by positivity)]

end P2M_a2a24b35

open scoped ComplexConjugate in
theorem solution (d : ℕ) (hd : 0 < d) {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra (partitionSet 1) d) Λ J) :
    ∃ iB iE : J,
      F.lab iB ≠ F.lab iE ∧ (∀ j : J, j = iB ∨ j = iE) ∧
      F.rep (diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩) iB iB = 1 ∧
      F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) iB iB = 0 ∧
      F.rep (diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩) iE iE = 1 ∧
      F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) iE iE = (d : ℂ) ∧
      F.E iB iB = diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ -
        (1 / (d : ℂ)) • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ ∧
      F.E iE iE = (1 / (d : ℂ)) • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ ∧
      (diagBasisUnscaled (partitionSet 1) d).norm (F.E iB iB) =
        Real.sqrt ((d : ℝ) ^ 2 + 1) / d ∧
      (diagBasisUnscaled (partitionSet 1) d).norm (F.E iE iE) = 1 / (d : ℝ) ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iB, iB), rfl⟩ ⟨one 1, Set.mem_univ _⟩ =
        ((d / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iE, iE), rfl⟩ ⟨one 1, Set.mem_univ _⟩ = 0 ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iB, iB), rfl⟩ ⟨pointGen 1 1, Set.mem_univ _⟩ =
        ((-1 / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iE, iE), rfl⟩ ⟨pointGen 1 1, Set.mem_univ _⟩ = 1 ∧
      (F.FT (diagBasisUnscaled (partitionSet 1) d)).conjTranspose *
        F.FT (diagBasisUnscaled (partitionSet 1) d) ≠ 1 := by
  obtain ⟨iB, iE, hlabne, hall, hMB, hME, hoff⟩ := P2M_a2a24b35.structure_lemma hd F
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hne : iB ≠ iE := fun h => hlabne (congrArg F.lab h)
  have hI : diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ = 1 := P2M_a2a24b35.eI_eq_one
  have hEB : F.E iB iB = diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ -
      (1 / (d : ℂ)) • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ := by
    apply F.rep_injective
    rw [F.rep_E (i := iB) (j := iB) rfl, map_sub, map_smul, hI, map_one]
    ext a b
    rcases hall a with ha | ha <;> rcases hall b with hb | hb <;> rw [ha, hb] <;>
      simp [Matrix.single_apply, Matrix.one_apply, hMB, hME, hoff _ _ hne, hoff _ _ hne.symm,
        hne, hne.symm, hdC, hd.ne']
  have hEE : F.E iE iE = (1 / (d : ℂ)) •
      diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ := by
    apply F.rep_injective
    rw [F.rep_E (i := iE) (j := iE) rfl, map_smul]
    ext a b
    rcases hall a with ha | ha <;> rcases hall b with hb | hb <;> rw [ha, hb] <;>
      simp [Matrix.single_apply, hMB, hME, hoff _ _ hne, hoff _ _ hne.symm, hne, hne.symm, hdC,
        hd.ne']
  have vBI : ((F.E iB iB : diagramAlgebra (partitionSet 1) d) :
      Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1) = 1 := by
    rw [hEB]
    show (leftMul d (one 1) - (1 / (d : ℂ)) • leftMul d (pointGen 1 1)) (one 1) (one 1) = 1
    rw [Matrix.sub_apply, Matrix.smul_apply, P2M_a2a24b35.leftMul_one, P2M_a2a24b35.LP_II,
      Matrix.one_apply_eq, smul_zero, sub_zero]
  have vBP : ((F.E iB iB : diagramAlgebra (partitionSet 1) d) :
      Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1) = -(1 / (d : ℂ)) := by
    rw [hEB]
    show (leftMul d (one 1) - (1 / (d : ℂ)) • leftMul d (pointGen 1 1)) (pointGen 1 1) (one 1) =
      -(1 / (d : ℂ))
    rw [Matrix.sub_apply, Matrix.smul_apply, P2M_a2a24b35.leftMul_one, P2M_a2a24b35.LP_PI,
      Matrix.one_apply_ne P2M_a2a24b35.one_ne_P.symm, smul_eq_mul, mul_one, zero_sub]
  have vEI : ((F.E iE iE : diagramAlgebra (partitionSet 1) d) :
      Matrix (Diagram 1) (Diagram 1) ℂ) (one 1) (one 1) = 0 := by
    rw [hEE]
    show ((1 / (d : ℂ)) • leftMul d (pointGen 1 1)) (one 1) (one 1) = 0
    rw [Matrix.smul_apply, P2M_a2a24b35.LP_II, smul_zero]
  have vEP : ((F.E iE iE : diagramAlgebra (partitionSet 1) d) :
      Matrix (Diagram 1) (Diagram 1) ℂ) (pointGen 1 1) (one 1) = 1 / (d : ℂ) := by
    rw [hEE]
    show ((1 / (d : ℂ)) • leftMul d (pointGen 1 1)) (pointGen 1 1) (one 1) = 1 / (d : ℂ)
    rw [Matrix.smul_apply, P2M_a2a24b35.LP_PI, smul_eq_mul, mul_one]
  have hnB : (diagBasisUnscaled (partitionSet 1) d).norm (F.E iB iB) =
      Real.sqrt ((d : ℝ) ^ 2 + 1) / d := by
    rw [P2M_a2a24b35.norm_eq, vBI, vBP, norm_one, norm_neg, norm_div, norm_one,
      Complex.norm_natCast, one_pow]
    exact P2M_a2a24b35.sqrt_aux hdR
  have hnE : (diagBasisUnscaled (partitionSet 1) d).norm (F.E iE iE) = 1 / (d : ℝ) := by
    rw [P2M_a2a24b35.norm_eq, vEI, vEP, norm_zero, norm_div, norm_one, Complex.norm_natCast,
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
  have hs0 : 0 < Real.sqrt ((d : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsC : ((Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hFT : ∀ (p : F.Idx) (a : (partitionSet 1 : Set (Diagram 1))),
      F.FT (diagBasisUnscaled (partitionSet 1) d) p a =
        (diagBasisUnscaled (partitionSet 1) d).inner (F.EI p) (diag (partitionSet 1) d a) /
          ((diagBasisUnscaled (partitionSet 1) d).norm (F.EI p) : ℂ) := fun _ _ => rfl
  have hEIB : F.EI (⟨(iB, iB), rfl⟩ : F.Idx) = F.E iB iB := rfl
  have hEIE : F.EI (⟨(iE, iE), rfl⟩ : F.Idx) = F.E iE iE := rfl
  have f1 : F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iB, iB), rfl⟩ ⟨one 1, Set.mem_univ _⟩ =
      ((d / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by
    refine (hFT _ _).trans ?_
    rw [hEIB, P2M_a2a24b35.inner_eq, hnB, vBI, vBP, P2M_a2a24b35.vI_I, P2M_a2a24b35.vI_P,
      map_one, one_mul, mul_zero, add_zero, Complex.ofReal_div, Complex.ofReal_div, one_div_div]
  have f2 : F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iE, iE), rfl⟩ ⟨one 1, Set.mem_univ _⟩ =
      0 := by
    refine (hFT _ _).trans ?_
    rw [hEIE, P2M_a2a24b35.inner_eq, vEI, vEP, P2M_a2a24b35.vI_I, P2M_a2a24b35.vI_P,
      map_zero, zero_mul, mul_zero, add_zero, zero_div]
  have f3 : F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iB, iB), rfl⟩
      ⟨pointGen 1 1, Set.mem_univ _⟩ = ((-1 / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by
    refine (hFT _ _).trans ?_
    rw [hEIB, P2M_a2a24b35.inner_eq, hnB, vBI, vBP, P2M_a2a24b35.vP_I, P2M_a2a24b35.vP_P,
      map_one, mul_zero, zero_add, mul_one, map_neg, map_div₀, map_one, Complex.conj_natCast,
      Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast]
    first
    | rw [div_div_eq_mul_div, neg_mul, one_div_mul_cancel hdC]
    | (field_simp; done)
    | (field_simp; ring)
  have f4 : F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iE, iE), rfl⟩
      ⟨pointGen 1 1, Set.mem_univ _⟩ = 1 := by
    refine (hFT _ _).trans ?_
    rw [hEIE, P2M_a2a24b35.inner_eq, hnE, vEI, vEP, P2M_a2a24b35.vP_I, P2M_a2a24b35.vP_P,
      map_zero, zero_mul, zero_add, mul_one, map_div₀, map_one, Complex.conj_natCast,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    exact div_self (one_div_ne_zero hdC)
  have hIdx : ∀ p : F.Idx, p = ⟨(iB, iB), rfl⟩ ∨ p = ⟨(iE, iE), rfl⟩ := by
    rintro ⟨⟨a, b⟩, hab⟩
    rcases hall a with ha | ha <;> rcases hall b with hb | hb
    · exact Or.inl (Subtype.ext (Prod.ext ha hb))
    · exfalso; apply hlabne; rw [← ha, ← hb]; exact hab
    · exfalso; apply hlabne; rw [← ha, ← hb]; exact hab.symm
    · exact Or.inr (Subtype.ext (Prod.ext ha hb))
  have hpne : (⟨(iB, iB), rfl⟩ : F.Idx) ≠ ⟨(iE, iE), rfl⟩ := fun h =>
    hne (congrArg FourierData.Idx.row h)
  have hsumIdx : ∀ f : F.Idx → ℂ, ∑ p, f p = f ⟨(iB, iB), rfl⟩ + f ⟨(iE, iE), rfl⟩ := fun f =>
    Fintype.sum_eq_add _ _ hpne (fun p hp => by
      rcases hIdx p with h | h
      · exact absurd h hp.1
      · exact absurd h hp.2)
  refine ⟨iB, iE, hlabne, hall, ?_, hMB, ?_, hME, hEB, hEE, hnB, hnE, f1, f2, f3, f4, ?_⟩
  · rw [hI, map_one, Matrix.one_apply_eq]
  · rw [hI, map_one, Matrix.one_apply_eq]
  · intro hU
    have h1 := congrFun (congrFun hU P2M_a2a24b35.sI) P2M_a2a24b35.sP
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
    rw [hsumIdx, Matrix.one_apply_ne P2M_a2a24b35.sI_ne_sP, f1, f2, f3, f4, star_zero, zero_mul,
      add_zero] at h1
    have hst : star (((d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) =
        (((d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hst, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h1
    have : (d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 + 1) * (-1 / Real.sqrt ((d : ℝ) ^ 2 + 1)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hdR.ne' hs0.ne') (div_ne_zero (by norm_num) hs0.ne')
    exact this h1
