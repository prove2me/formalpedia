-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_sum_repr_stacked_248f42ef1bd9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:14.097539+00:00
-- url     : https://prove2.me/submissions/b794e998-c5c4-49a8-9c21-9de35671ac7d

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable {F F' : HermLattice K i} {P : Ideal (MRing (stackedBlocks T))} [P.IsPrime]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
theorem _root_.solution {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (ψ : dualLattice F) :
    ∑ s, (b.repr ψ s * a s) • (b' s : Fin i → K) = ψ := by
  have h := congrArg (fun x : dualLattice F => (x : Fin i → K)) (b.sum_repr ψ)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hab, mul_smul]
end GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
