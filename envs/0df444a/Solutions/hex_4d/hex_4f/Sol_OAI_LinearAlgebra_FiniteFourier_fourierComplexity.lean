-- Prove2me | solution 1 for OAI.LinearAlgebra.FiniteFourier.fourierComplexity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:03:11.027225+00:00
-- url     : https://prove2.me/submissions/e194f8ca-af9f-4894-bb89-073589b048f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
import Theorems.hex_76.hex_d8.Thm_OAI_LinearAlgebra_FiniteFourier_batchedFourierComplexity
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Algebra.MvPolynomial.Monad

universe u v

section
section
namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
section
variable (G K : Type*) [AddCommGroup G] [Field K] [Fintype G]
/-- Under the splitting hypothesis the character group has the same order as the group. -/
theorem card_character (h : Admissible G K) : Fintype.card (Character G K) = Fintype.card G := by
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  simpa [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) K

end
end FiniteFourier
end LinearAlgebra
end OAI

-- ===== from OpenAI Circuit.lean (openai/math 3344da5), bundle definitions removed =====
namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

end Circuit
section Existence

variable {K I O : Type*} [Semiring K]

/-- A row obtainable from the current registers by a free readout. -/
private def HasRow {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = (f x)

private theorem hasRow_step {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (g : BinaryGate K (I ⊕ Fin r)) : HasRow (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

/-- Add one weighted input to an available output in a single gate. -/
private theorem addInput {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (i : I) (a : K) :
    ∃ g : BinaryGate K (I ⊕ Fin r), HasRow (p.step g) (fun x => a * x i + f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero =>
    refine ⟨⟨.inl i, .inl i, a, 0⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]
  | scaled c w =>
    refine ⟨⟨.inl i, w, a, c⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]

private theorem addRow [DecidableEq I] {r : ℕ} (p : Program K I r) (s : Finset I)
    (f : I → K) : ∃ n ≤ r + s.card, ∃ q : Program K I n,
      (∀ u, HasRow p u → HasRow q u) ∧ HasRow q (fun x => ∑ i ∈ s, f i * x i) := by
  induction s using Finset.induction with
  | empty => exact ⟨r, by simp, p, fun _ h => h, .zero, by simp [Readout.eval]⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, q, hpq, hrow⟩ := ih
    obtain ⟨g, hg⟩ := addInput hrow i (f i)
    refine ⟨n + 1, ?_, q.step g, fun u h => hasRow_step (hpq u h) _, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · simpa only [Finset.sum_insert hi] using hg

private theorem addRows [Fintype I] (t : Finset O) (M : Matrix O I K) :
    ∃ n ≤ t.card * Fintype.card I, ∃ q : Program K I n,
      ∀ o ∈ t, HasRow q (fun x => ∑ i, M o i * x i) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, .nil, by simp⟩
  | @insert o t ho ih =>
    obtain ⟨r, hr, p, hrows⟩ := ih
    obtain ⟨n, hn, q, hpq, hrow⟩ := addRow p Finset.univ (M o)
    refine ⟨n, ?_, q, fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem ho, Nat.succ_mul]
      exact hn.trans (Nat.add_le_add_right hr _)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrow
      · exact hpq _ (hrows j hj)

/-- The row-by-row construction realizes every finite matrix, including empty formats. -/
theorem realizableAtMost_card_mul_card [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (Fintype.card O * Fintype.card I) := by
  classical
  obtain ⟨n, hn, q, hrows⟩ := addRows Finset.univ M
  choose z hz using fun o => hrows o (Finset.mem_univ o)
  refine ⟨n, hn, ⟨q, z⟩, ?_⟩
  ext o i
  change (z o).eval (Sum.elim _ _) = _
  rw [hz]
  simp [Pi.single_apply, mul_ite]

/-- Least number of binary linear gates needed to apply a matrix. -/
theorem realizableAtMost_complexity [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (complexity M) := by
  classical
  exact Nat.sInf_mem (s := {n | RealizableAtMost M n}) ⟨_, realizableAtMost_card_mul_card M⟩

theorem complexity_le_iff [Fintype I] [Fintype O] (M : Matrix O I K) (s : ℕ) :
    complexity M ≤ s ↔ RealizableAtMost M s := by
  constructor
  · intro h
    obtain ⟨r, hr, p, hp⟩ := realizableAtMost_complexity M
    exact ⟨r, hr.trans h, p, hp⟩
  · intro h
    classical
    exact Nat.sInf_le h

end Existence
end FiniteFourier
end LinearAlgebra
end OAI

-- ===== from OpenAI CircuitReindex.lean (openai/math 3344da5) =====
namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

/-- Substitute a scaled wire at both sources of a gate. -/
def BinaryGate.rewire (g : BinaryGate K W) (f : W → K × W') : BinaryGate K W' where
  left := (f g.left).2
  right := (f g.right).2
  leftCoeff := g.leftCoeff * (f g.left).1
  rightCoeff := g.rightCoeff * (f g.right).1

theorem BinaryGate.eval_rewire (g : BinaryGate K W) (f : W → K × W') (v : W' → K) :
    (g.rewire f).eval v = g.eval (fun w => (f w).1 * v (f w).2) := by
  simp [rewire, eval, mul_assoc]

/-- Substitute at the source of a free readout and multiply its coefficient. -/
def Readout.rewire (r : Readout K W) (z : K) (f : W → K × W') : Readout K W' :=
  match r with
  | .zero => .zero
  | .scaled c w => .scaled (z * c * (f w).1) (f w).2

theorem Readout.eval_rewire (r : Readout K W) (z : K) (f : W → K × W') (v : W' → K) :
    (r.rewire z f).eval v = z * r.eval (fun w => (f w).1 * v (f w).2) := by
  cases r <;> simp [rewire, eval, mul_assoc]

/-- A substitution on inputs acts identically on internal state wires. -/
def Program.wireMap {r : ℕ} (f : I → K × I') : I ⊕ Fin r → K × (I' ⊕ Fin r)
  | .inl i => ((f i).1, .inl (f i).2)
  | .inr j => (1, .inr j)

/-- Relabel and scale input wires, at identical gate count. -/
def Program.rewire (f : I → K × I') : {r : ℕ} → Program K I r → Program K I' r
  | _, .nil => .nil
  | _, .step p g => .step (p.rewire f) (g.rewire (wireMap f))

theorem Program.value_rewire {r : ℕ} (p : Program K I r) (f : I → K × I') (x : I' → K) :
    (p.rewire f).value x = p.value (fun i => (f i).1 * x (f i).2) := by
  induction p with
  | nil => rfl
  | step p g ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (g.rewire (wireMap f)).eval _ = g.eval _
      rw [BinaryGate.eval_rewire]
      congr 1
      funext w
      cases w <;> simp [wireMap, ih]
    · exact congrFun ih k

/-- A circuit with relabeled, scaled inputs and relabeled, scaled outputs. -/
def Circuit.rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O) :
    Circuit K I' O' s where
  program := p.program.rewire f
  output o := (p.output (g o).2).rewire (g o).1 (Program.wireMap f)

theorem Circuit.eval_rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O)
    (x : I' → K) (o : O') :
    (p.rewire f g).eval x o = (g o).1 * p.eval (fun i => (f i).1 * x (f i).2) (g o).2 := by
  simp only [eval, rewire, Readout.eval_rewire, Program.value_rewire]
  congr 2
  funext w
  cases w <;> simp [Program.wireMap]

end Semiring

section

variable [CommSemiring K]

private theorem programValue_scale {s : ℕ} (p : Program K I s) (v : I → K) (a : K) :
    p.value (fun j => a * v j) = fun j => a * p.value v j := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun j => a * v j) (p.value (fun j => a * v j)) w =
        a * Sum.elim v (p.value v) w := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun i => congrFun ih i) j
    change g.eval _ = a * g.eval _
    simp only [BinaryGate.eval, hw]
    ring

private theorem circuitEval_scale {s : ℕ} (p : Circuit K I O s) (v : I → K) (a : K) (o : O) :
    p.eval (fun j => a * v j) o = a * p.eval v o := by
  simp only [Circuit.eval, programValue_scale]
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled c w => cases w <;> simp [Readout.eval] <;> ring

/-- Matrix entries after independent index bijections and diagonal scalings. -/
theorem Circuit.matrix_rewire_equiv {s : ℕ} (p : Circuit K I O s) (eo : O ≃ O') (ei : I ≃ I')
    (a : I → K) (b : O' → K) (o : O') (i : I') :
    (p.rewire (fun j => (a j, ei j)) (fun k => (b k, eo.symm k))).matrix o i =
      b o * (a (ei.symm i) * p.matrix (eo.symm o) (ei.symm i)) := by
  classical
  unfold Circuit.matrix
  rw [eval_rewire]
  have he : (fun j : I => a j * (Pi.single i (1 : K) : I' → K) (ei j)) =
      fun j => a (ei.symm i) * (Pi.single (ei.symm i) (1 : K) : I → K) j := by
    funext j
    by_cases h : j = ei.symm i
    · simp [h]
    · simp [h, (ei.eq_symm_apply.not).mp h]
  change b o * p.eval (fun j => a j * (Pi.single i (1 : K) : I' → K) (ei j)) (eo.symm o) = _
  rw [he, circuitEval_scale]

/-- Input and output permutations cost no binary gates. -/
theorem RealizableAtMost.reindex {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (eo : O ≃ O') (ei : I ≃ I') : RealizableAtMost (Matrix.reindex eo ei M) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  refine ⟨r, hr, p.rewire (fun i => (1, ei i)) (fun o => (1, eo.symm o)), ?_⟩
  ext o i
  simpa [Matrix.reindex] using p.matrix_rewire_equiv eo ei (fun _ => 1) (fun _ => 1) o i

theorem complexity_reindex [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    (M : Matrix O I K) (eo : O ≃ O') (ei : I ≃ I') :
    complexity (Matrix.reindex eo ei M) = complexity M := by
  apply le_antisymm
  · exact (complexity_le_iff ..).2 ((realizableAtMost_complexity M).reindex eo ei)
  · apply (complexity_le_iff ..).2
    simpa using (realizableAtMost_complexity (Matrix.reindex eo ei M)).reindex eo.symm ei.symm

end

variable [Field K]

end FiniteFourier
end LinearAlgebra
end OAI

-- ===== from OpenAI FeedbackReindex.lean (openai/math 3344da5) =====
namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {K I O I' O' : Type*} [Field K] {s : ℕ}

private def scaledReindex (M : Matrix O I K) (eo : O ≃ O') (ei : I ≃ I')
    (b : O' → K) (a : I' → K) : Matrix O' I' K :=
  Matrix.of fun o i => b o * M (eo.symm o) (ei.symm i) * a i

namespace Feedback

private def gateSubst {W V : Type*} (g : BinaryGate K W) (e : W ≃ V) (a : V → K) :
    BinaryGate K V :=
  g.rewire fun w => (a (e w), e w)

private def readSubst {W V : Type*} (r : Readout K W) (e : W ≃ V) (a : V → K) (b : K) :
    Readout K V :=
  r.rewire b fun w => (a (e w), e w)

private theorem gateRow_subst {W V : Type*} (g : BinaryGate K W) (e : W ≃ V)
    (a : V → K) (v : V) : gateRow (gateSubst g e a) v = gateRow g (e.symm v) * a v := by
  classical
  obtain ⟨w,rfl⟩ := e.surjective v
  simp only [gateRow, gateSubst, BinaryGate.rewire, Pi.add_apply, Pi.single_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, add_mul]
  split_ifs <;> simp_all

private theorem readRow_subst {W V : Type*} (r : Readout K W) (e : W ≃ V)
    (a : V → K) (b : K) (v : V) :
    readRow (readSubst r e a b) v = b * readRow r (e.symm v) * a v := by
  classical
  obtain ⟨w,rfl⟩ := e.surjective v
  cases r with
  | zero => simp [readSubst, Readout.rewire, readRow]
  | scaled c z => by_cases h : w = z <;>
      simp [readSubst, Readout.rewire, readRow, h]

private def scaled (F : Feedback K I O s) (eo : O ≃ O') (ei : I ≃ I')
    (b : O' → K) (a : I' → K) : Feedback K I' O' s where
  equation j := gateSubst (F.equation j) (ei.sumCongr (Equiv.refl _)) (Sum.elim a fun _ => 1)
  output o := readSubst (F.output (eo.symm o)) (ei.sumCongr (Equiv.refl _)) (Sum.elim a fun _ => 1) (b o)

variable (F : Feedback K I O s) (eo : O ≃ O') (ei : I ≃ I') (b : O' → K) (a : I' → K)

private theorem state_scaled : (scaled F eo ei b a).stateMatrix = F.stateMatrix := by
  ext i j
  simp [stateMatrix, scaled, gateRow_subst]

private theorem matrix_scaled : (scaled F eo ei b a).matrix = scaledReindex F.matrix eo ei b a := by
  ext o i
  unfold matrix scaledReindex
  rw [state_scaled]
  simp only [Matrix.add_apply, Matrix.mul_apply, inputMatrix, readInput, readState,
    scaled, readRow_subst, gateRow_subst, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, mul_one,
    Matrix.of_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Feedback

/-- Independent relabelings and coordinate scalings keep the exact feedback-state budget. -/
theorem FeedbackAtMost.scaledReindex {M : Matrix O I K} {S : ℕ} (h : FeedbackAtMost M S)
    (eo : O ≃ O') (ei : I ≃ I') (b : O' → K) (a : I' → K) :
    FeedbackAtMost (Matrix.of fun o i => b o * M (eo.symm o) (ei.symm i) * a i) S := by
  obtain ⟨s, hs, F, hf, rfl⟩ := h
  exact ⟨s, hs, F.scaled eo ei b a, by simpa [Feedback.Regular, Feedback.state_scaled] using hf,
    F.matrix_scaled eo ei b a⟩

end

end

end FiniteFourier
end LinearAlgebra
end OAI

-- ===== from OpenAI FeedbackBorderReindex.lean (openai/math 3344da5) =====
namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix MvPolynomial
noncomputable section

variable {K I O I' O' : Type*} [Field K]

private theorem eval_scale_rename {L : Type*} [Field L] (f : O' × I' → O × I)
    (b : O' → L) (a : I' → L) (v : O × I → L) (p : MvPolynomial (O' × I') L) :
    eval v (bind₁ (fun ij => C (b ij.1) * X (f ij) * C (a ij.2)) p) =
      eval (fun ij => b ij.1 * v (f ij) * a ij.2) p := by
  change eval₂Hom (RingHom.id L) v _ = _
  rw [eval₂Hom_bind₁]
  simp only [map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
  rfl

/-- Scaling matrix rows and columns and reindexing them preserves the state bound in closure. -/
theorem GeometricBorderAtMost.scaledReindex {M : Matrix O I K} {s : ℕ}
    (h : GeometricBorderAtMost M s) (eo : O ≃ O') (ei : I ≃ I') (b : O' → K) (a : I' → K) :
    GeometricBorderAtMost (Matrix.of fun o i => b o * M (eo.symm o) (ei.symm i) * a i) s := by
  intro p hp
  let b' : O' → AlgebraicClosure K := fun o => algebraMap K (AlgebraicClosure K) (b o)
  let a' : I' → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (a i)
  let f : O' × I' → O × I := fun ij => (eo.symm ij.1, ei.symm ij.2)
  let q := bind₁ (fun ij => C (b' ij.1) * X (f ij) * C (a' ij.2)) p
  have hq (A : Matrix O I (AlgebraicClosure K)) (hA : FeedbackAtMost A s) :
      eval (fun ij => A ij.1 ij.2) q = 0 := by
    dsimp only [q]
    rw [eval_scale_rename]
    exact hp (Matrix.of fun o i => b' o * A (eo.symm o) (ei.symm i) * a' i) (hA.scaledReindex eo ei b' a')
  have he := h q hq
  dsimp only [q] at he
  rw [eval_scale_rename] at he
  simpa only [b', a', f, Matrix.of_apply, map_mul] using he

theorem GeometricBorderAtMost.reindex {M : Matrix O I K} {s : ℕ}
    (h : GeometricBorderAtMost M s) (eo : O ≃ O') (ei : I ≃ I') :
    GeometricBorderAtMost (Matrix.reindex eo ei M) s := by
  have he : Matrix.reindex eo ei M =
      Matrix.of (fun o i => (1 : K) * M (eo.symm o) (ei.symm i) * 1) := by
    ext o i
    simp [Matrix.reindex]
  rw [he]
  exact h.scaledReindex eo ei (fun _ => 1) (fun _ => 1)

end

end FiniteFourier
end LinearAlgebra
end OAI

end
end

section
section
namespace OAI
namespace LinearAlgebra
namespace FiniteFourier


/-- The one-block batch is the block's matrix, reindexed along `Fin n × Fin 1 ≃ Fin n`. -/
theorem batchMatrix_fin_one {K : Type v} [Field K] {n : ℕ} (B : FourierBlock.{u,v} K n) :
    batchMatrix (fun _ : Fin 1 => B) =
      Matrix.reindex (Equiv.prodUnique (Fin n) (Fin 1)).symm
        (Equiv.prodUnique (Fin n) (Fin 1)).symm B.matrix := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hj : j = j' := Subsingleton.elim _ _
  subst hj
  simp [batchMatrix, Matrix.blockDiagonal_apply_eq]

/-- The geometric feedback border of a matrix lies in its joint error border at
every nonnegative budget (both errors may be taken to be zero). -/
theorem GeometricBorderAtMost.jointError' {K : Type v} [Field K] {I O : Type*} [Fintype I]
    [Fintype O] {M : Matrix O I K} {S : ℕ} (h : GeometricBorderAtMost M S)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : JointErrorBorderAtMost M S r t := by
  classical
  intro p hp
  apply h p
  intro A hA
  simpa using hp A 0 0 hA (by simpa using hr) (by simpa [matrixEntryCount] using ht)

/-- The one-transform theorem is the case `J = 1` of the batched theorem, with both
error budgets unused. -/
theorem fourierComplexity_dev : FourierComplexityTheorem.{u,v} := by
  obtain ⟨c, β, η, hc, hβ, hη, H⟩ := batchedFourierComplexity.{u,v}
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, ?_⟩
  intro G K _ _ _ hG h2
  let n := Fintype.card G
  let B : Bool → FourierBlock.{u,v} K n := fun b =>
    { G := G, admissible := hG, points := (Fintype.equivFin G).symm,
      frequencies := (Fintype.equivFinOfCardEq (card_character G K hG)).symm, inverse := b }
  have hcxF : complexity (batchMatrix (fun _ : Fin 1 => B false)) =
      complexity (fourierMatrix G K) := by
    rw [batchMatrix_fin_one, complexity_reindex]
    simp only [B, FourierBlock.matrix, Bool.false_eq_true, if_false]
    exact complexity_reindex _ _ _
  have hcxI : complexity (batchMatrix (fun _ : Fin 1 => B true)) =
      complexity (inverseFourierMatrix G K) := by
    rw [batchMatrix_fin_one, complexity_reindex]
    simp only [B, FourierBlock.matrix, if_true]
    exact complexity_reindex _ _ _
  have hb := fun b => HC K (fun _ : Fin 1 => B b) le_rfl h2
  simp only [Nat.cast_one, one_mul] at hb
  have hF := hb false
  have hI := hb true
  rw [hcxF] at hF
  rw [hcxI] at hI
  refine ⟨hF.1, hI.1, ?_⟩
  intro S hS
  have hpos1 : (0 : ℝ) ≤ β * n := by positivity
  have hpos2 : (0 : ℝ) ≤ η * n * ((2 : ℕ) : ℝ) ^ (Real.sqrt (Real.logb ((2 : ℕ) : ℝ) n) / (8 : ℕ)) := by
    positivity
  rcases hS with hS | hS
  · apply hF.2 S
    rw [batchMatrix_fin_one]
    apply GeometricBorderAtMost.jointError' _ hpos1 hpos2
    apply GeometricBorderAtMost.reindex
    simp only [B, FourierBlock.matrix, Bool.false_eq_true, if_false]
    exact hS.reindex _ _
  · apply hI.2 S
    rw [batchMatrix_fin_one]
    apply GeometricBorderAtMost.jointError' _ hpos1 hpos2
    apply GeometricBorderAtMost.reindex
    simp only [B, FourierBlock.matrix, if_true]
    exact hS.reindex _ _

end FiniteFourier
end LinearAlgebra
end OAI

end
end

section
open OAI.LinearAlgebra.FiniteFourier

theorem solution : FourierComplexityTheorem.{u,v} := by
  apply OAI.LinearAlgebra.FiniteFourier.fourierComplexity_dev <;> assumption

end
