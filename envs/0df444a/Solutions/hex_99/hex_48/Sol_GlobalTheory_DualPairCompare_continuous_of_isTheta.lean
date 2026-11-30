-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.continuous_of_isTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:01:33.059183+00:00
-- url     : https://prove2.me/submissions/227ce7a2-dd39-4670-8ad3-d75da3c4a88b

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
import Theorems.hex_aa.hex_11.Thm_GlobalTheory_DualPairCompare_gen_continuous
import Theorems.hex_6e.hex_af.Thm_GlobalTheory_DualPairCompare_continuous_realMat
import Theorems.hex_04.hex_0b.Thm_GlobalTheory_DualPairCompare_exists_coMat
import Theorems.hex_9e.hex_e5.Thm_GlobalTheory_DualPairCompare_continuous_hsymp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.DualPairCompare
theorem _root_.solution {A B : HSp D} {ψ : AddChar (AF D.host.F) ℂ} (hψ : Continuous ψ) {g : HeisenbergWeilMatrices.WA A B → ℂ}
    (hg : HeisenbergWeilMatrices.IsTheta ψ g) : Continuous g := by
  obtain ⟨-, hs, U, hU, hl⟩ := hg
  obtain ⟨co, c1, c2, -⟩ := exists_coMat D A.rank B.rank
  exact gen_continuous ψ hψ HeisenbergWeilMatrices.hsymp (continuous_hsymp A B) ((realMat D _ _).comp co)
    ((continuous_realMat D _ _).comp c1) U hU g (fun w => (hs w).continuous.comp c1)
    fun d hd x => congrFun (hl _ hd (c2 d)) x
end GlobalTheory.DualPairCompare
