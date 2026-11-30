-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_monomial_673c136091aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:12:59.39102+00:00
-- url     : https://prove2.me/submissions/9490cb16-83d6-4015-a03a-81b0d2954472

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution [Fintype T] (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    (m : (Σ κ, stackedBlocks T κ) →₀ ℕ) (c : ℤ) :
    biEval b b' (monomial m c) =
      C (C (formEvalFrac b b' (monomial m c)) * X () ^ (∑ s, m s)) * X () ^ (∑ s, secW s * m s) := by
  have hE : formEvalFrac b b' (monomial m c) = (c : ProjField K i) * ∏ s, formEvalFrac b b' (X s) ^ m s := by
    rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp [map_pow]
  rw [hE, monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp only [biEval, coe_eval₂Hom, eval₂_X, map_pow, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, eq_intCast, map_intCast]
  ring
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
