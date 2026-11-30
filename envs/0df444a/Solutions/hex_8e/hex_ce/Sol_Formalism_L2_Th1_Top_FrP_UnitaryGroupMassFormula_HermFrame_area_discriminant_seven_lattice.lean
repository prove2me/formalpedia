-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.area_discriminant_seven_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:40:43.563329+00:00
-- url     : https://prove2.me/submissions/29b85408-42b3-47cb-99a3-6004795ca686

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
import Theorems.hex_a5.hex_a5.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_period_lattice_disc_seven_first_period
import Theorems.hex_84.hex_f4.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_period_lattice_disc_seven_second_period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution : area L7 = Real.sqrt 7 / 2 := by
  rw [area, period_lattice_disc_seven_first_period, period_lattice_disc_seven_second_period]
  simp [cmTheta, Complex.div_im]
  positivity
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
