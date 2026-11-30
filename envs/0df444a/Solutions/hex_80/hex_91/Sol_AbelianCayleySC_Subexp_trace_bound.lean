-- Prove2me | solution 1 for AbelianCayleySC.Subexp.trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:33:54.916837+00:00
-- url     : https://prove2.me/submissions/1bc39ec7-431c-4a72-af11-fb59e31b78e6

import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open Finset
namespace AbelianCayleySC.Subexp

/-- **§5, Case 3 display on p.14** (trace method). For every undirected `d`-regular graph on
`n` vertices (loops allowed), the number of normalized-Laplacian eigenvalues at most `1/2`,
counted with multiplicity, is at most `4n/d`. -/
theorem _root_.solution {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsymm : IsUndirected adj) (d : ℕ)
    (hd : 1 ≤ d) (hreg : IsRegular adj d) :
    (mulLap adj hsymm d (1 / 2) : ℝ) ≤ 4 * (Fintype.card V : ℝ) / (d : ℝ) := by
  classical
  let A : Matrix V V ℝ := normAdj adj d
  let hL := normLap_isHermitian adj hsymm d
  let U := hL.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℝ _ U
  let f (i : V) : ℝ := 1 - hL.eigenvalues i
  let D : Matrix V V ℝ := Matrix.diagonal f
  have hL' : normLap adj d = E (Matrix.diagonal hL.eigenvalues) := by
    simpa [E, U, Function.comp_def] using hL.spectral_theorem
  have hA : A = E D := by
    have hh : A = 1 - normLap adj d := by
      change A = 1 - (1 - A)
      abel
    rw [hh, hL']
    change 1 - E (Matrix.diagonal hL.eigenvalues) = E (Matrix.diagonal f)
    have hES : (1 : Matrix V V ℝ) - E (Matrix.diagonal hL.eigenvalues) =
        E ((1 : Matrix V V ℝ) - Matrix.diagonal hL.eigenvalues) := by
      rw [map_sub, map_one]
    rw [hES]
    congr 1
    change (1 : Matrix V V ℝ) - Matrix.diagonal hL.eigenvalues =
      Matrix.diagonal (fun i => 1 - hL.eigenvalues i)
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
  have htrace : (A * A).trace = ∑ i : V, f i ^ 2 := by
    calc
      (A * A).trace = (E (D * D)).trace := by rw [hA, map_mul]
      _ = (D * D).trace := by
        simp only [E, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
          Unitary.coe_star_mul_self, Matrix.one_mul]
      _ = ∑ i : V, f i ^ 2 := by simp [D, Matrix.diagonal_mul_diagonal, pow_two]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdiag (i : V) : (A * A) i i = 1 / (d : ℝ) := by
    have hs (j : V) : A j i = A i j := by
      change (if adj j i then 1 / (d : ℝ) else 0) = (if adj i j then 1 / (d : ℝ) else 0)
      have hiff : adj j i ↔ adj i j := ⟨hsymm j i, hsymm i j⟩
      simp only [hiff]
    rw [Matrix.mul_apply]
    simp_rw [hs]
    have hterm (j : V) : A i j * A i j =
        if adj i j then (1 / (d : ℝ)) * (1 / (d : ℝ)) else 0 := by
      by_cases hj : adj i j <;> simp [A, normAdj, hj]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, hreg i, nsmul_eq_mul]
    field_simp [hd0]
  have hsum : (∑ i : V, f i ^ 2) = (Fintype.card V : ℝ) / (d : ℝ) := by
    rw [← htrace, Matrix.trace]
    simp [hdiag, nsmul_eq_mul, div_eq_mul_inv]
  let s := (univ : Finset V).filter (fun i => hL.eigenvalues i ≤ 1 / 2)
  have hcount : mulLap adj hsymm d (1 / 2) = s.card := by
    apply Fintype.card_subtype
  have hsmall : (s.card : ℝ) * (1 / 4) ≤ ∑ i ∈ s, f i ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hhi := (Finset.mem_filter.mp hi).2
    dsimp [f]
    nlinarith [sq_nonneg (hL.eigenvalues i - 1 / 2)]
  have hall : (∑ i ∈ s, f i ^ 2) ≤ ∑ i : V, f i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  rw [hcount]
  rw [mul_div_assoc]
  rw [← hsum]
  linarith only [hsmall.trans hall]


end AbelianCayleySC.Subexp
