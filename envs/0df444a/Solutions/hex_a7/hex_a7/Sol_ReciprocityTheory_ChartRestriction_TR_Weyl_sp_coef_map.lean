-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_coef_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:37:53.738589+00:00
-- url     : https://prove2.me/submissions/e611b7fe-5d25-401d-8699-b7b7e2c4bd45

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Definitions.hex_de.hex_39.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] M) (ψ : N →ₗ[ℂ] ℂ) (x : M ⊗[ℂ] N) :
    TensorProduct.rid ℂ M (ψ.lTensor M (TensorProduct.map f LinearMap.id x)) =
      f (TensorProduct.rid ℂ M (ψ.lTensor M x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m y => simp
  | add x y hx hy => simp only [map_add, hx, hy]
end ReciprocityTheory.ChartRestriction.TR.Weyl
