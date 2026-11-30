-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.cmap_eC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:09.07617+00:00
-- url     : https://prove2.me/submissions/735eb01d-6882-4fc0-96d3-4b2e48e5fd94

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Theorems.hex_9f.hex_60.Thm_PositivityTheory_KB_NaturalTheta_eC_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution {H : Type} [Group H] (f : G →* H) (n : ℕ) :
    cmap f n ∘ₗ (eC G n).toLinearMap =
      (eC H n).toLinearMap ∘ₗ
        (Finsupp.lmapDomain ℤ ℤ (fun (g : Fin n → G) i => f (g i))).baseChange ℝ := by
  refine TensorProduct.AlgebraTensorModule.ext fun r x => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, tmul_add,
      map_add] at hx hy ⊢
    rw [hx, hy]
  | single g a =>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.baseChange_tmul, eC_single, cmap, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
end PositivityTheory.KB.NaturalTheta
