-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_isSelfDualAt_latticeAt_std_6580c02785bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:31:43.585747+00:00
-- url     : https://prove2.me/submissions/213d9842-a4cb-43f4-b6da-a9f35a7b4cd2

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
import Theorems.hex_60.hex_c5.Thm_P2M_GroundTheory_Heights__Theta_isSelfDualAt_one_d669e8f04ee8
import Theorems.hex_48.hex_7b.Thm_P2M_GroundTheory_Heights__Theta_latticeAt_std_ac2faad46428

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (M : ℕ) :
    IsSelfDualAt v (unitForm F E M) (latticeAt v (stdLattice M)) := by
  rw [latticeAt_std]
  exact isSelfDualAt_one v M
end GroundTheory.Heights₂.Theta
