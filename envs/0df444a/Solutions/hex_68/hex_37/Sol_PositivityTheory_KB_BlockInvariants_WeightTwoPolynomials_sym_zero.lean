-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.sym_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:23:55.596113+00:00
-- url     : https://prove2.me/submissions/3fa4a8fc-c3d2-46b6-b505-3496ded5921c

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_3d.hex_05.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_eval_polyOf
import Theorems.hex_4a.hex_17.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_nu_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
open MvPolynomial
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (φ : Matrix (Fin q → ι) (Fin q → ι) ℂ →ₗ[ℂ] ℂ) (x : Fin q → Matrix ι ι ℂ)
    (h0 : ∀ t : Fin q → ℂ, φ (tp q (∑ j, t j • x j)) = 0) :
    φ (∑ σ : Equiv.Perm (Fin q), mt (fun j => x (σ j))) = 0 := by
  have hP : polyOf φ x = 0 := MvPolynomial.funext fun t => by rw [eval_polyOf, h0, map_zero]
  have hc := congrArg (coeff (∑ j : Fin q, Finsupp.single j 1)) hP
  rw [coeff_zero, polyOf, coeff_sum] at hc
  have hX : ∀ f : Fin q → Fin q, (∏ j, X (f j) : MvPolynomial (Fin q) ℂ) =
      monomial (∑ j, Finsupp.single (f j) 1) 1 := fun f => by
    rw [monomial_sum_one]; rfl
  simp only [hX, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero] at hc
  rw [← Finset.sum_filter] at hc
  have hfil : (Finset.univ.filter fun f : Fin q → Fin q =>
      (∑ j, Finsupp.single (f j) 1 : Fin q →₀ ℕ) = ∑ j, Finsupp.single j 1) =
      Finset.univ.map ⟨fun σ : Equiv.Perm (Fin q) => (σ : Fin q → Fin q), DFunLike.coe_injective⟩ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
      nu_iff]
    exact ⟨fun h => ⟨Equiv.ofBijective f h, rfl⟩, fun ⟨σ, hσ⟩ => hσ ▸ σ.bijective⟩
  rw [hfil, Finset.sum_map] at hc
  rw [map_sum]
  exact hc
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
