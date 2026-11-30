-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.continuous_hsymp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:46.72247+00:00
-- url     : https://prove2.me/submissions/14ae2716-bb9e-4933-898a-b0c68e4652fd

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
import Theorems.hex_f3.hex_4b.Thm_GlobalTheory_DualPairCompare_gen_cont_herm
import Theorems.hex_e8.hex_b5.Thm_GlobalTheory_DualPairCompare_continuous_cA
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (A B : HSp D) : Continuous fun p : HeisenbergWeilMatrices.WA A B × HeisenbergWeilMatrices.WA A B => HeisenbergWeilMatrices.hsymp p.1 p.2 :=
  continuous_const.mul ((IsModuleTopology.continuous_of_linearMap (HeisenbergWeilMatrices.trA D)).comp
    (gen_cont_herm (cA D) (continuous_cA D) (HeisenbergWeilMatrices.gramInvA A) (HeisenbergWeilMatrices.gramA B) (incA D D.host.xi0)))
end GlobalTheory.DualPairCompare
