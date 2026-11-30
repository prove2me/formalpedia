-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.Infra.circuit_run_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:46:36.2321+00:00
-- url     : https://prove2.me/submissions/27c51bcc-9f2e-4d35-bd08-f49eff1bd203

import Definitions.hex_ee.hex_d3.Def_InvariantMoneySecurity_Decomposition_UniformCircuits
set_option autoImplicit false
open scoped ComplexOrder

noncomputable section

namespace InvariantMoneySecurity.Decomposition.LA1

open InvariantMoneySecurity.Decomposition
open Classical

/-- Split a register along an injection of wires: the wires in the range, and the rest. -/
def splitEquiv {m w : ℕ} (emb : Fin m ↪ Fin w) :
    Bits w ≃ Bits m × ({j : Fin w // j ∉ Set.range emb} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range emb) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective emb emb.injective).symm (Equiv.refl Bool))
      (Equiv.refl _))

theorem split_fst {m w : ℕ} (emb : Fin m ↪ Fin w) (a : Bits w) :
    (splitEquiv emb a).1 = a ∘ emb := by
  funext k; rfl

theorem split_snd {m w : ℕ} (emb : Fin m ↪ Fin w) (a : Bits w)
    (j : {j : Fin w // j ∉ Set.range emb}) : (splitEquiv emb a).2 j = a j.val := rfl

theorem agree_iff {m w : ℕ} (emb : Fin m ↪ Fin w) (a b : Bits w) :
    (∀ j, j ∉ Set.range emb → a j = b j) ↔ (splitEquiv emb a).2 = (splitEquiv emb b).2 := by
  constructor
  · intro h; funext j; rw [split_snd, split_snd]; exact h j j.2
  · intro h j hj
    have := congrFun h ⟨j, hj⟩
    simpa [split_snd] using this

theorem gate_op_eq {w : ℕ} (g : LocalGate w) :
    g.operator = (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) g.matrix
      (1 : Matrix ({j : Fin w // j ∉ Set.range g.wires} → Bool)
        ({j : Fin w // j ∉ Set.range g.wires} → Bool) ℂ)).submatrix
      (splitEquiv g.wires) (splitEquiv g.wires) := by
  ext a b
  simp only [LocalGate.operator, Matrix.submatrix_apply]
  rw [show splitEquiv g.wires a = ((splitEquiv g.wires a).1, (splitEquiv g.wires a).2) from rfl,
    show splitEquiv g.wires b = ((splitEquiv g.wires b).1, (splitEquiv g.wires b).2) from rfl,
    Matrix.kronecker_apply, split_fst, split_fst]
  by_cases h : ∀ j, j ∉ Set.range g.wires → a j = b j
  · rw [if_pos h, (agree_iff g.wires a b).1 h, Matrix.one_apply_eq, mul_one]
  · rw [if_neg h, Matrix.one_apply_ne (fun e => h ((agree_iff g.wires a b).2 e)), mul_zero]

theorem gate_unitary {w : ℕ} (g : LocalGate w) :
    g.operator.conjTranspose * g.operator = 1 := by
  rw [gate_op_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, g.unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem foldl_unitary {w : ℕ} (gs : List (LocalGate w)) (U : Matrix (Bits w) (Bits w) ℂ)
    (hU : U.conjTranspose * U = 1) :
    (gs.foldl (fun U g => g.operator * U) U).conjTranspose *
      (gs.foldl (fun U g => g.operator * U) U) = 1 := by
  induction gs generalizing U with
  | nil => simpa using hU
  | cons g gs ih =>
    rw [List.foldl_cons]
    apply ih
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.operator.conjTranspose,
      gate_unitary, Matrix.one_mul, hU]

theorem circ_unitary {i o : ℕ} (C : Circuit i o) : C.operator.conjTranspose * C.operator = 1 := by
  unfold Circuit.operator
  exact foldl_unitary _ _ (by simp)

theorem init_apply {i o : ℕ} (C : Circuit i o) (a : Bits C.width) (b : Bits i) :
    C.initializer a b = if splitEquiv C.inputWire a = (b, fun _ => false) then 1 else 0 := by
  unfold Circuit.initializer
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ ?_
    · rw [split_fst]; exact h1
    · funext j; rw [split_snd]; exact h2 j j.2
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← split_fst]; exact congrArg Prod.fst h
    · intro j hj
      have := congrFun (congrArg Prod.snd h) ⟨j, hj⟩
      rwa [split_snd] at this

theorem init_isometry {i o : ℕ} (C : Circuit i o) :
    C.initializer.conjTranspose * C.initializer = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, init_apply]
  rw [Finset.sum_eq_single ((splitEquiv C.inputWire).symm (b, fun _ => false))]
  · simp only [Equiv.apply_symm_apply, if_true, star_one, one_mul]
    by_cases h : b = b'
    · subst h; simp
    · rw [if_neg, Matrix.one_apply_ne h]
      intro e; exact h (congrArg Prod.fst e)
  · intro a _ ha
    have : splitEquiv C.inputWire a ≠ (b, fun _ => false) := by
      intro e; apply ha; rw [← e]; simp
    simp [this]
  · simp

/-- The state before the final partial trace. -/
def sigma {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    Matrix (Bits C.width) (Bits C.width) ℂ :=
  C.operator * (C.initializer * ρ * C.initializer.conjTranspose) * C.operator.conjTranspose

theorem sigma_psd {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ)
    (hρ : ρ.PosSemidef) : (sigma C ρ).PosSemidef :=
  (hρ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _

theorem sigma_trace {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    (sigma C ρ).trace = ρ.trace := by
  unfold sigma
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, circ_unitary, Matrix.one_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, init_isometry, Matrix.one_mul]

theorem run_eq {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    C.run ρ = ∑ q, (sigma C ρ).submatrix
      (fun x => (splitEquiv C.outputWire).symm (x, q))
      (fun x => (splitEquiv C.outputWire).symm (x, q)) := by
  ext x y
  set e := splitEquiv C.outputWire
  have key : ∀ a b : Bits C.width,
      (a ∘ C.outputWire = x ∧ b ∘ C.outputWire = y ∧
        ∀ j, j ∉ Set.range C.outputWire → a j = b j) ↔
      ((e a).1 = x ∧ (e b).1 = y ∧ (e a).2 = (e b).2) := by
    intro a b; rw [split_fst, split_fst, agree_iff]
  simp only [Circuit.run, Matrix.sum_apply, Matrix.submatrix_apply]
  trans ∑ a, ∑ b, if ((e a).1 = x ∧ (e b).1 = y ∧ (e a).2 = (e b).2) then sigma C ρ a b else 0
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_congr (key a b) rfl rfl
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single (y, q)]
    · simp
    · intro v _ hv
      rw [if_neg]; rintro ⟨-, h1, h2⟩; exact hv (Prod.ext h1 h2.symm)
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro v _
    rw [if_neg]; rintro ⟨h, -⟩; exact hp h
  · simp

end InvariantMoneySecurity.Decomposition.LA1

open InvariantMoneySecurity.Decomposition in
theorem solution {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (C.run ρ).PosSemidef ∧ (C.run ρ).trace = 1 := by
  rw [InvariantMoneySecurity.Decomposition.LA1.run_eq]
  constructor
  · exact Matrix.posSemidef_sum _ fun q _ =>
      (InvariantMoneySecurity.Decomposition.LA1.sigma_psd C ρ hρ).submatrix _
  · rw [Matrix.trace_sum, ← htr, ← InvariantMoneySecurity.Decomposition.LA1.sigma_trace C ρ]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (InvariantMoneySecurity.Decomposition.LA1.splitEquiv C.outputWire).symm.sum_comp
      (fun a => InvariantMoneySecurity.Decomposition.LA1.sigma C ρ a a)
