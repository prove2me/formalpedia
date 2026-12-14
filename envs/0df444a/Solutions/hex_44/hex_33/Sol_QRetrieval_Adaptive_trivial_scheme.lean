-- Prove2me | solution 1 for QRetrieval.Adaptive.trivial_scheme
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:54.870625+00:00
-- url     : https://prove2.me/submissions/7f92bf41-2458-4a6b-b74a-914ab9363c11

import Mathlib
import Definitions.hex_31.hex_40.Def_QRetrieval_Adaptive_CompressionScheme

open QAlgorithms QRetrieval.Adaptive
open scoped Kronecker

private noncomputable def bitH (m : ℕ) :=
  (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ hadamard ⊗ₖ (1 : Matrix Unit Unit ℂ)

private lemma bitH_unitary (m : ℕ) : bitH m ∈ Matrix.unitaryGroup _ ℂ := by
  have h : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
    have hs : star hadamard = hadamard := by
      ext a b
      cases a <;> cases b <;> simp [Matrix.star_apply, hadamard]
    rw [Matrix.mem_unitaryGroup_iff, hs, hadamard_mul_self]
  exact Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary (one_mem _) h) (one_mem _)

private lemma bitH_square (m : ℕ) : bitH m * bitH m = 1 := by
  unfold bitH
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hadamard_mul_self,
    one_mul, one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private noncomputable def readBit {m : ℕ} (i : Fin m) : QueryAlg (Fin m) Bool Unit 1 where
  start := ket ((i, false), ())
  start_unit := by simp [ket]
  U := fun _ => ⟨bitH m, bitH_unitary m⟩

private lemma phase_on_bitH {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    act (controlledPhaseOracle x ⊗ₖ (1 : Matrix Unit Unit ℂ))
        (act (bitH m) (ket ((i, false), ()))) =
      act (bitH m) (ket ((i, x i), ())) := by
  unfold controlledPhaseOracle
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  ext ⟨⟨j, b⟩, u⟩
  simp only [act, ket, EuclideanSpace.single, PiLp.ofLp_single, WithLp.ofLp_toLp,
    Matrix.mulVec_single_one, Matrix.mulVec_diagonal, Matrix.col_apply]
  by_cases h : j = i
  · subst j
    cases b <;> cases x i <;> simp [bitH, hadamard]
  · simp [bitH, h]

private lemma readBit_final {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (readBit i).finalState (controlledPhaseOracle x) = ket ((i, x i), ()) := by
  change act (bitH m) (act (controlledPhaseOracle x ⊗ₖ (1 : Matrix Unit Unit ℂ))
    (act (bitH m) (ket ((i, false), ())))) = _
  rw [phase_on_bitH]
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, bitH_square,
    Matrix.one_mulVec, WithLp.toLp_ofLp]

theorem solution : ∀ m n t : ℕ, 1 ≤ t →
    ∃ S : CompressionScheme m n m t, S.Valid := by
  intro m n t ht
  refine ⟨{ store := fun x => x.1
            W := Unit
            T := 1
            T_le := ht
            query := readBit
            out := fun _ z => z.1.2 }, ?_⟩
  intro x i
  change probEvent ((readBit i).finalState (controlledPhaseOracle x.1))
    (fun z => z.1.2 = x.1 i) = 1
  rw [readBit_final]
  unfold probEvent
  rw [Finset.sum_eq_single_of_mem ((i, x.1 i), ()) (by simp)]
  · simp [prob, ket]
  · intro z _ hz
    simp [prob, ket, EuclideanSpace.inner_single_left, hz]
