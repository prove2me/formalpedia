-- Prove2me | solution 1 for DissipativeQC.Clock.gate_removal
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T10:19:24.447326+00:00
-- url     : https://prove2.me/submissions/ab5213dd-b86d-429c-97c6-d9333fb48491

import Definitions.hex_9d.hex_e9.Def_DissipativeQC_Clock_Model

noncomputable section
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

namespace GateRemovalProof

open DissipativeQC.Clock Matrix

variable {N T : ℕ}

theorem kron_single_mul (A B : Matrix (Qubits N) (Qubits N) ℂ) (a b c d : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ)) * (B ⊗ₖ single c d (1 : ℂ)) =
      if b = c then (A * B) ⊗ₖ single a d (1 : ℂ) else 0 := by
  rw [← Matrix.mul_kronecker_mul]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne (h := h), Matrix.kronecker_zero]

theorem conjTranspose_kron_single (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ))ᴴ = Aᴴ ⊗ₖ single b a (1 : ℂ) := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  ext i j
  by_cases h1 : b = i <;> by_cases h2 : a = j <;> simp [Matrix.single, h1, h2]

theorem prod_reverse_ofFn_succ {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    (List.ofFn f).reverse.prod =
      f (Fin.last n) * (List.ofFn fun i : Fin n => f i.castSucc).reverse.prod := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem gatePrefix_zero (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) :
    gatePrefix U 0 = 1 := by
  simp [gatePrefix]

theorem gatePrefix_succ (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (t : Fin T) :
    gatePrefix U t.succ = U t * gatePrefix U t.castSucc := by
  unfold gatePrefix
  exact prod_reverse_ofFn_succ (n := t.val) (fun k => U ⟨k.val, lt_of_lt_of_le k.isLt t.isLt⟩)

theorem gatePrefix_unitary (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Qubits N) ℂ) (t : Fin (T + 1)) :
    gatePrefix U t ∈ Matrix.unitaryGroup (Qubits N) ℂ := by
  unfold gatePrefix
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hU _

theorem sum_one_kron_single :
    ∑ s : Fin (T + 1), (1 : Matrix (Qubits N) (Qubits N) ℂ) ⊗ₖ single s s (1 : ℂ) = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, and_false, if_false]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s = i
    · subst hs; simp [hij]
    · simp [hs]

/-- Conjugation by `W` of a single clock block. -/
theorem W_conj (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    gateRemoval U * (A ⊗ₖ single a b (1 : ℂ)) * (gateRemoval U)ᴴ =
      (gatePrefix U a * A * (gatePrefix U b)ᴴ) ⊗ₖ single a b (1 : ℂ) := by
  have hWh : (gateRemoval U)ᴴ = ∑ t, (gatePrefix U t)ᴴ ⊗ₖ single t t (1 : ℂ) := by
    rw [gateRemoval, Matrix.conjTranspose_sum]
    simp only [conjTranspose_kron_single]
  rw [hWh, gateRemoval, Matrix.sum_mul, Matrix.sum_mul, Finset.sum_eq_single a]
  · rw [kron_single_mul, if_pos rfl, Matrix.mul_sum, Finset.sum_eq_single b]
    · rw [kron_single_mul, if_pos rfl]
    · intro t _ ht
      rw [kron_single_mul, if_neg (Ne.symm ht)]
    · simp
  · intro s _ hs
    rw [kron_single_mul, if_neg hs, Matrix.zero_mul]
  · simp

/-- A Lindblad term is covariant under unitary conjugation. -/
theorem term_conj {ι : Type} [Fintype ι] [DecidableEq ι] (W L' X : Matrix ι ι ℂ)
    (hW : Wᴴ * W = 1) :
    (W * L' * Wᴴ) * ((W * X * Wᴴ) * (W * L' * Wᴴ)ᴴ) -
        (1 / 2 : ℂ) • ((W * L' * Wᴴ)ᴴ * (W * L' * Wᴴ) * (W * X * Wᴴ) +
          (W * X * Wᴴ) * ((W * L' * Wᴴ)ᴴ * (W * L' * Wᴴ))) =
      W * (L' * (X * L'ᴴ) - (1 / 2 : ℂ) • (L'ᴴ * L' * X + X * (L'ᴴ * L'))) * Wᴴ := by
  have hWY : ∀ Y : Matrix ι ι ℂ, Wᴴ * (W * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hWY,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul]

end GateRemovalProof

open DissipativeQC.Clock GateRemovalProof Matrix

theorem solution (N T : ℕ)
    (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Qubits N) ℂ) :
    gateRemoval U ∈ Matrix.unitaryGroup (Sys N T) ℂ ∧
    (∀ X : Matrix (Sys N T) (Sys N T) ℂ,
      dqcGen U (gateRemoval U * X * (gateRemoval U)ᴴ) =
        gateRemoval U * dqcGen (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ)) X * (gateRemoval U)ᴴ) ∧
    (∀ μ : ℂ, (dqcGen U).HasEigenvalue μ ↔
      (dqcGen (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ))).HasEigenvalue μ) := by
  set W := gateRemoval U with hWdef
  set I1 : Fin T → Matrix (Qubits N) (Qubits N) ℂ := fun _ => 1 with hI1
  have hG : ∀ t, gatePrefix U t * (gatePrefix U t)ᴴ = 1 := fun t =>
    Matrix.mem_unitaryGroup_iff.mp (gatePrefix_unitary U hU t)
  -- `W` is unitary
  have hWWh : W * Wᴴ = 1 := by
    have hWh : Wᴴ = ∑ t, (gatePrefix U t)ᴴ ⊗ₖ single t t (1 : ℂ) := by
      rw [hWdef, gateRemoval, Matrix.conjTranspose_sum]
      simp only [conjTranspose_kron_single]
    rw [hWh, hWdef, gateRemoval, Matrix.sum_mul]
    simp only [Matrix.mul_sum, kron_single_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hG]
    exact sum_one_kron_single
  have hWu : W ∈ Matrix.unitaryGroup (Sys N T) ℂ := Matrix.mem_unitaryGroup_iff.mpr hWWh
  have hWhW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWu
  -- every jump operator is conjugated by `W`
  have hjump : ∀ k, jumpOps U k = W * jumpOps I1 k * Wᴴ := by
    intro k
    rcases k with i | t
    · simp only [jumpOps, Sum.elim_inl, resetOp]
      rw [hWdef, W_conj, gatePrefix_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    · simp only [jumpOps, Sum.elim_inr, stepOp, hI1, Matrix.conjTranspose_one]
      rw [Matrix.mul_add, Matrix.add_mul, hWdef, W_conj, W_conj, gatePrefix_succ, Matrix.mul_one,
        Matrix.mul_one, Matrix.mul_assoc, hG, Matrix.mul_one, Matrix.conjTranspose_mul,
        ← Matrix.mul_assoc, hG, Matrix.one_mul]
  -- covariance of the generator
  have hcov : ∀ X, dqcGen U (W * X * Wᴴ) = W * dqcGen I1 X * Wᴴ := by
    intro X
    unfold dqcGen lindbladian
    simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hjump k]
    exact term_conj W (jumpOps I1 k) X hWhW
  refine ⟨hWu, hcov, fun μ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨Y, hY⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hY
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := Wᴴ * Y * W)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    have hYW : W * (Wᴴ * Y * W) * Wᴴ = Y := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWWh, Matrix.one_mul, Matrix.mul_assoc, hWWh,
        Matrix.mul_one]
    have h1 := hcov (Wᴴ * Y * W)
    rw [hYW, hY.1] at h1
    refine ⟨?_, fun h0 => hY.2 ?_⟩
    · have hWZ : ∀ Z : Matrix (Sys N T) (Sys N T) ℂ, Wᴴ * (W * Z) = Z := fun Z => by
        rw [← Matrix.mul_assoc, hWhW, Matrix.one_mul]
      calc dqcGen I1 (Wᴴ * Y * W)
          = Wᴴ * (W * dqcGen I1 (Wᴴ * Y * W) * Wᴴ) * W := by
            simp only [Matrix.mul_assoc, hWZ, hWhW, Matrix.mul_one]
        _ = Wᴴ * (μ • Y) * W := by rw [h1]
        _ = μ • (Wᴴ * Y * W) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    · rw [← hYW, h0, Matrix.mul_zero, Matrix.zero_mul]
  · obtain ⟨X, hX⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hX
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := W * X * Wᴴ)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, hcov, hX.1,
      Matrix.mul_smul, Matrix.smul_mul]
    refine ⟨rfl, fun h0 => hX.2 ?_⟩
    have h2 := congrArg (fun Z => Wᴴ * Z * W) h0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWhW, Matrix.one_mul, Matrix.mul_assoc, hWhW,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h2
    exact h2
