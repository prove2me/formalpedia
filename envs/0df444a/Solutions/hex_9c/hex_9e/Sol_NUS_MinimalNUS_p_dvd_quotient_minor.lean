-- Prove2me | solution 1 for NUS.MinimalNUS.p_dvd_quotient_minor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:08.680808+00:00
-- url     : https://prove2.me/submissions/02ce38f9-6b69-4be4-bce5-8721390afa81

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_28.hex_c1.Thm_NUS_lin_pi_decomp
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_56.hex_a1.Thm_NUS_MinimalNUS_p_dvd_det_mul
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n K : ℕ} [Fact p.Prime]
    (S : MinimalNUS p n) (P : S.Pairing)
    (Q : Submodule ℤ (Fin n → ℤ)) (hQ : Q ≤ S.colLat P)
    (hQr : Module.finrank ℤ Q = n - K)
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q))
    (hKn : K ≤ n) (hK1 : 1 ≤ K)
    (t : Fin (K - 1) → Sym2 (Fin n)) (c : Fin ((K - 1) + 1)) :
    (p : ℤ) ∣ (Matrix.of fun i j =>
      b.repr (Submodule.Quotient.mk (S.rho P (t i)))
        (finCongr (Nat.sub_add_cancel hK1) (c.succAbove j))).det := by
  classical
  let inc : Fin (K - 1) ↪ Fin K :=
    ⟨fun j => finCongr (Nat.sub_add_cancel hK1) (c.succAbove j),
      fun _ _ h => by simpa using h⟩
  let bQ := Module.finBasisOfFinrankEq ℤ Q hQr
  let e := Module.Basis.sumQuot bQ b
  let I := Fin (n - K) ⊕ Fin (K - 1)
  let rows : I → (Fin n → ℤ) := Sum.elim (fun i => bQ i) (fun j => S.rho P (t j))
  let cols : I → (Fin (n - K) ⊕ Fin K) := Sum.map id inc
  have hcard : Fintype.card (Fin (n - 1)) = Fintype.card I := by
    simp [I]
    omega
  let er : Fin (n - 1) ≃ I := Fintype.equivOfCardEq hcard
  let v : Fin (n - 1) → (Fin n → ℤ) := fun r => rows (er r)
  have hv : ∀ r, v r ∈ S.colLat P := by
    intro r
    change rows (er r) ∈ S.colLat P
    rcases hri : er r with i | j
    · change (bQ i : Fin n → ℤ) ∈ S.colLat P
      exact hQ (bQ i).2
    · change S.rho P (t j) ∈ S.colLat P
      exact Submodule.subset_span (Set.mem_range_self (t j))
  let U : Matrix (Fin n) (Fin (n - 1)) ℤ := fun a j =>
    e.repr (Pi.single a 1) (cols (er j))
  have hmul : Matrix.of v * U =
      (Matrix.of fun r s => e.repr (rows r) (cols s)).reindex er.symm er.symm := by
    ext r j
    rw [Matrix.mul_apply]
    simpa [Matrix.of_apply, U, v, Matrix.reindex_apply] using
      (lin_pi_decomp (e.coord (cols (er j))) (rows (er r))).symm
  have hp := S.p_dvd_det_mul P v hv U
  rw [hmul, Matrix.det_reindex_self] at hp
  have hblock : (Matrix.of fun r s => e.repr (rows r) (cols s)) =
      Matrix.fromBlocks (1 : Matrix (Fin (n - K)) (Fin (n - K)) ℤ) 0
        (Matrix.of fun i j => e.repr (S.rho P (t i)) (Sum.inl j))
        (Matrix.of fun i j =>
          b.repr (Submodule.Quotient.mk (S.rho P (t i))) (inc j)) := by
    ext r s
    rcases r with i | i <;> rcases s with j | j
    · simp [e, rows, cols, bQ, Matrix.one_apply, Finsupp.single_apply]
    · simp [e, rows, cols, bQ]
    · simp [rows, cols]
    · exact Module.Basis.sumQuot_repr_inr bQ b (S.rho P (t i)) (inc j)
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hp
  simpa [inc] using hp
end MinimalNUS
end NUS
