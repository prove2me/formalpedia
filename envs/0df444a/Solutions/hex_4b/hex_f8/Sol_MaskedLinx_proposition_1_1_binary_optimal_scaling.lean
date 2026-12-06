-- Prove2me | solution 1 for MaskedLinx.proposition_1_1_binary_optimal_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:14:46.927911+00:00
-- url     : https://prove2.me/submissions/86ea7287-2a75-4a04-8022-194c68e4bb24

import Mathlib
import Definitions.hex_9e.hex_24.Def_MaskedLinx_linx
import Definitions.hex_e2.hex_39.Def_MaskedLinx_IsOptimalSolution
namespace MaskedLinx

/-- **Proposition 1.1 (a binary optimal solution certifies an optimal scaling).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Proposition 1.1, p.2:
"If x̂ ∈ {0,1}ⁿ is an optimal solution of (2) for γ = γ̂, then γ̂ is optimal.
That is, linx(C,s;γ̂) = min_{γ>0} linx(C,s;γ)."

The conclusion "`= min_{γ>0}`" is stated as: `linx(C,s;γ̂) ≤ linx(C,s;γ)` for every `γ > 0`
(and `γ̂ > 0` is itself in the range).

**Formalization Note.** `C` is positive semidefinite: the paper's standing assumption (§1, p.1)
that `C` is a covariance matrix. Indices are `Fin n`. -/

theorem _root_.solution (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosSemidef) (s : ℕ) (γhat : ℝ) (hγhat : 0 < γhat) (xhat : Fin n → ℝ)
    (hbin : ∀ i, xhat i = 0 ∨ xhat i = 1) (hopt : IsOptimalSolution C s γhat xhat) :
    ∀ γ : ℝ, 0 < γ → linx C s γhat ≤ linx C s γ := by
  classical
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if xhat j = 1 then C i j else (1 : Matrix (Fin n) (Fin n) ℝ) i j
  let w (g : ℝ) := fun i => if xhat i = 1 then g else 1
  have sym (j k) : C k j = C j k := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hC.isHermitian.eq j) k
  have card : (Finset.univ.filter (fun i => xhat i = 1)).card = s := by
    have h : ∑ i, (if xhat i = 1 then (1:ℝ) else 0) = ∑ i, xhat i := by
      apply Finset.sum_congr rfl; intro i _; rcases hbin i with h|h <;> simp [h]
    rw [hopt.1.1] at h; exact_mod_cast (by simpa using h : ((Finset.univ.filter (fun i => xhat i=1)).card:ℝ) = s)
  have gram (g : ℝ) : linxMatrix C g xhat = B * Matrix.diagonal (w g) * B.conjTranspose := by
    ext i j
    have extra : Matrix.diagonal (fun k => 1-xhat k) i j = ∑ k, ((1:Matrix (Fin n) (Fin n) ℝ) i k * (1-xhat k)) * (1:Matrix (Fin n) (Fin n) ℝ) j k := by
      by_cases h : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,h,eq_comm] 
    simp only [linxMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, extra]
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rcases hbin k with h|h <;> simp [B,w,h,sym j k] <;> ring
  have form (g : ℝ) (hg : 0 < g) : linxObjective C s g xhat = if B.det=0 then ⊥ else ((1/2 * Real.log (B.det^2) : ℝ) : EReal) := by
    have pd : (linxMatrix C g xhat).PosSemidef := by
      rw [gram]; apply Matrix.PosSemidef.mul_mul_conjTranspose_same; apply Matrix.posSemidef_diagonal_iff.mpr; intro i; dsimp [w]; split <;> positivity
    have det : (linxMatrix C g xhat).det = g^s * B.det^2 := by
      rw [gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]; simp [w,Finset.prod_ite,card,Matrix.det_conjTranspose] <;> ring
    by_cases hb : B.det=0
    · simp [linxObjective,pd.posDef_iff_det_ne_zero,det,hb]
    · simp [linxObjective,pd.posDef_iff_det_ne_zero,det,hb,hg.ne',Real.log_mul,Real.log_pow] <;> ring_nf
  intro g hg
  calc
    linx C s γhat ≤ linxObjective C s γhat xhat := iSup_le fun y => iSup_le fun hy => hopt.2 y hy
    _ = linxObjective C s g xhat := (form _ hγhat).trans (form _ hg).symm
    _ ≤ linx C s g := le_iSup_of_le xhat (le_iSup_of_le hopt.1 le_rfl)

end MaskedLinx
