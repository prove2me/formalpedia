-- Prove2me | solution 1 for GlobalTheory.SeeSaw.offOfShape_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:48:42.058752+00:00
-- url     : https://prove2.me/submissions/8843b148-72df-4cc3-a974-d449708fbd75

import Mathlib
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VacOfShape
import Definitions.hex_b8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFirstStepFlatMapSupportAllStatement
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselSecondStepFlatSupportRamifiedStatement
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawSupportOffLevelOfLatticeShape
import Theorems.hex_c4.hex_06.Thm_GlobalTheory_SeeSaw_offOfShape_of_supp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_87.hex_3d.Thm_GlobalTheory_T_besselToJacobiFirstStepFlatMapSupport_all
import Theorems.hex_03.hex_7f.Thm_GlobalTheory_T_jacobiToBessel_second_step_flat_support_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7}
namespace GlobalTheory.SeeSaw
theorem _root_.solution : ∀ D : D7, OffOfShape D := fun D => offOfShape_of_supp (GlobalTheory.T.besselToJacobiFirstStepFlatMapSupport_all D) (GlobalTheory.T.jacobiToBessel_second_step_flat_support_ramified D)
end GlobalTheory.SeeSaw
