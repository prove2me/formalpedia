-- Prove2me | solution 1 for WildeQIT.Covering.lemma_A_0_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:06:13.168368+00:00
-- url     : https://prove2.me/submissions/203105d4-75e6-4296-bcef-17a385f7c3bf

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCT
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem tr_cfc (A : Matrix n n ℂ) (hA : A.IsHermitian) (g : ℝ → ℝ) :
    (Matrix.trace (cfc g A)).re = ∑ i, g (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  set U := hA.eigenvectorUnitary with hU
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) with hD
  have e : (Unitary.conjStarAlgAut ℂ _ U) D = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := rfl
  rw [e, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, hD, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp, Complex.coe_algebraMap, Complex.ofReal_re]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem tn_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A = ∑ i, |hA.eigenvalues i| := by
  have sa : IsSelfAdjoint A := hA
  have h : CFC.sqrt (A.conjTranspose * A) = cfc (fun t : ℝ => ‖t‖) A := by
    rw [← Matrix.star_eq_conjTranspose]
    exact CFC.abs_eq_cfc_norm A sa
  unfold WildeQIT.traceNorm
  rw [h, tr_cfc A hA]
  exact Finset.sum_congr rfl (fun i _ => Real.norm_eq_abs _)

/-- The eigenvalue is the quadratic form at the eigenvector, which is a unit vector. -/
theorem eig_quad (A : Matrix n n ℂ) (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i = (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i))).re := by
  exact hA.eigenvalues_eq i

theorem trace_as_basis (A M : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∑ i, star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) = M.trace := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have uu : U * star U = 1 := Unitary.coe_mul_star_self _
  have e : ∀ i, star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) = (star U * M * U) i i := by
    intro i
    have col : ∀ k, U k i = (hA.eigenvectorBasis i) k := fun k => hA.eigenvectorUnitary_apply k i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.star_apply, Matrix.mul_apply, Pi.star_apply, col]
    all_goals first | rfl | (congr 1) | skip
    all_goals exact Finset.sum_congr rfl (fun l _ => by rw [col])
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  show Matrix.trace (star U * M * U) = _
  rw [Matrix.trace_mul_cycle, uu, Matrix.one_mul]

end WCT
end

open Matrix
open scoped ComplexOrder
namespace WildeQIT.Covering

/-- **Lemma A.0.2** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
Appendix A, eq. (A.1), p. 739). Suppose that the operators `ω̂` and `ω` have trace less than or
equal to one, and that `ω̂` lies in the operator interval `[(1 − ε)ω, (1 + ε)ω]`. Then
`‖ω̂ − ω‖₁ ≤ ε`.

**Formalization Note.** Operators on a finite-dimensional `H` are matrices over a finite index
type. "Trace less than or equal to one" is `Tr ω ≤ 1` in the order of `ℂ` (`ComplexOrder`), which
also says the trace is real. The operator interval is the Loewner order:
`(1 − ε)ω ≤ ω̂` and `ω̂ ≤ (1 + ε)ω` are `PosSemidef` differences. `‖·‖₁` is the published
unhalved `WildeQIT.traceNorm`.

**Correction.** The page states no range for `ε`; the hypothesis `0 ≤ ε` is added, because the
printed claim is false for negative `ε`: `ω̂ = ω = 0`, `ε = −1` satisfies every printed assumption
(`0 = (1 ± ε)·0`), while `‖ω̂ − ω‖₁ = 0 > −1`. The book applies the lemma only with `ε ∈ (0, 1)`. -/
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n]
    (ωhat ω : Matrix n n ℂ) (hωhat : ωhat.trace ≤ 1) (hω : ω.trace ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hlow : (ωhat - ((1 - ε : ℝ) : ℂ) • ω).PosSemidef)
    (hup : (((1 + ε : ℝ) : ℂ) • ω - ωhat).PosSemidef) :
    traceNorm (ωhat - ω) ≤ ε  := by
  classical
  set D := ωhat - ω with hD
  have a : (D + (ε:ℂ) • ω).PosSemidef := by
    have e : D + (ε:ℂ) • ω = ωhat - ((1 - ε : ℝ) : ℂ) • ω := by
      rw [hD, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [e]; exact hlow
  have b : ((ε:ℂ) • ω - D).PosSemidef := by
    have e : (ε:ℂ) • ω - D = ((1 + ε : ℝ) : ℂ) • ω - ωhat := by
      rw [hD, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; abel
    rw [e]; exact hup
  have herm : D.IsHermitian := by
    have h := a.1.sub b.1
    have e : D + (ε:ℂ) • ω - ((ε:ℂ) • ω - D) = (2:ℝ) • D := by
      rw [two_smul]; abel
    rw [e] at h
    have h2 : ((2:ℝ) • D).conjTranspose = (2:ℝ) • D := h
    rw [Matrix.conjTranspose_smul, star_trivial] at h2
    exact smul_right_injective _ (two_ne_zero' ℝ) h2
  rw [WCT.tn_eq D herm]
  have each : ∀ i, |herm.eigenvalues i| ≤ ε * (dotProduct (star ⇑(herm.eigenvectorBasis i)) (Matrix.mulVec ω ⇑(herm.eigenvectorBasis i))).re := by
    intro i
    set v := ⇑(herm.eigenvectorBasis i) with hv
    have q := WCT.eig_quad D herm i
    rw [← hv] at q
    have h1 := a.re_dotProduct_nonneg v
    have h2 := b.re_dotProduct_nonneg v
    rw [Matrix.add_mulVec, dotProduct_add, map_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h1 h2
    rw [← q] at h1 h2
    rw [abs_le]; constructor <;> linarith
  refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, WCT.trace_as_basis D ω herm]
  have : ω.trace.re ≤ 1 := by
    have h := (Complex.le_def.1 hω).1
    simpa using h
  exact mul_le_of_le_one_right hε this


end WildeQIT.Covering

