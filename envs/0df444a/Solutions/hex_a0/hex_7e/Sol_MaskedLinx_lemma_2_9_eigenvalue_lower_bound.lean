-- Prove2me | solution 1 for MaskedLinx.lemma_2_9_eigenvalue_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:57:47.085276+00:00
-- url     : https://prove2.me/submissions/1b5873af-9671-4ad1-8130-00d7c0632d3d

import Mathlib
import Definitions.hex_9e.hex_24.Def_MaskedLinx_linx
namespace MaskedLinx

/-- **Lemma 2.9 (eigenvalue lower bound on the linx bound).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Lemma 2.9, p.6:
"For any positive-semidefinite order-n matrix C and integer 0 < s < n,
linx(C,s) ≥ ½ log ∏_{i=1}^{n} ((s/n)λᵢ² + 1 − s/n), where λ1,...,λn are the eigenvalues of C."

**Formalization Note.** `linx(C,s)` is the unscaled bound (1), i.e. `linx C s 1`. The
eigenvalues are `hC.isHermitian.eigenvalues`, listed with multiplicity in some order (the product
does not depend on it). The product is positive, so `Real.log` is the true logarithm. -/

theorem _root_.solution (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosSemidef) (s : ℕ) (hs0 : 0 < s) (hsn : s < n) :
    ((((1 / 2 : ℝ) * Real.log (∏ i, ((s : ℝ) / n * hC.isHermitian.eigenvalues i ^ 2
        + 1 - (s : ℝ) / n))) : ℝ) : EReal) ≤ linx C s 1 := by
  classical
  let t : ℝ := s / (n:ℝ)
  have hn : (0:ℝ) < n := by exact_mod_cast hs0.trans hsn
  have ht : 0 < t := div_pos (by exact_mod_cast hs0) hn
  have lt : t < 1 := (div_lt_one hn).mpr (by exact_mod_cast hsn)
  let x : Fin n → ℝ := fun _ => t
  have feasible : x ∈ feasibleSet (Fin n) s := by
    refine ⟨?_,fun _ => ⟨ht.le,lt.le⟩⟩
    simp [x,t,hn.ne',mul_div_cancel₀,field]
  let H := hC.isHermitian
  let d := H.eigenvalues
  let D := Matrix.diagonal d
  let u := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℝ _ u
  have spec : T D = C := H.spectral_theorem.symm
  have const (z : ℝ) : Matrix.diagonal (fun _ : Fin n => z) = z • 1 := by
    ext i j; by_cases ij : i=j <;> simp [Matrix.diagonal,Matrix.one_apply,ij]
  have mat : linxMatrix C 1 x = t • (C*C) + (1-t) • 1 := by simp [linxMatrix,x,const,Matrix.mul_smul,Matrix.smul_mul]
  have pd : (linxMatrix C 1 x).PosDef := by
    rw [mat]; apply Matrix.PosDef.posSemidef_add
    · simpa [sq] using (hC.pow 2).smul ht.le
    · exact Matrix.PosDef.one.smul (sub_pos.mpr lt)
  let b (i : Fin n) := t*d i^2 + 1-t
  have diag : t • (D*D) + (1-t) • 1 = Matrix.diagonal b := by
    rw [←const]; ext i j; by_cases ij : i=j <;> simp [D,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,ij,b,pow_two] <;> ring
  have rep : linxMatrix C 1 x = T (Matrix.diagonal b) := by
    rw [mat,←diag,map_add,map_smul,map_smul,map_one,map_mul,spec]
  have det : (linxMatrix C 1 x).det = ∏ i, b i := by
    rw [rep,show T (Matrix.diagonal b) = ↑u * Matrix.diagonal b * star (u : Matrix _ _ ℝ) from rfl,Matrix.det_mul_comm,←Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul,Matrix.det_diagonal]
  have low : linxObjective C s 1 x ≤ linx C s 1 := le_iSup_of_le x (le_iSup_of_le feasible le_rfl)
  simpa [linxObjective,pd,det,b,t,d,H] using (low : linxObjective C s 1 x ≤ linx C s 1)

end MaskedLinx
