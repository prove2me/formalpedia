-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_blockReading_whole_00e04d17559a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:24:08.569197+00:00
-- url     : https://prove2.me/submissions/a611f3f3-b949-4e12-a935-aef28ae2ec10

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_44.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Examples
import Definitions.hex_2c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightObjects
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Theorems.hex_fd.hex_06.Thm_P2M_GroundTheory_Heights__Heights_mCoordIdeal_eq_ker_9a86be206417
import Theorems.hex_51.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_aeval_of_hom_cce1d9985939
import Theorems.hex_30.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_mCoordIdeal_wholePoint_a4938a3c5b51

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable (n)
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (D : AddBlockData (ArithVariety.whole n)) :
    D.BlockReading (wholePoint n) D.elt where
  ideal_eq := (mCoordIdeal_wholePoint n).symm
  ext_eq := by
    have h : D.plusCoord (wholePoint n) D.elt = D.extVal := by
      funext v
      rcases v with ⟨_ | k, i⟩ <;> rfl
    rw [h, mCoordIdeal_eq_ker]
    rfl
  reads j g h _ _ _ _ _ := by
    have hg := aeval_of_hom n (ArithVariety.whole n).mkF g
    have hh := aeval_of_hom n (ArithVariety.whole n).mkF h
    exact ⟨fun e ↦ hg.symm.trans (e.trans (congrArg _ hh)),
      fun e ↦ hg.trans (e.trans (congrArg _ hh.symm))⟩
end GroundTheory.Heights₂.Heights
