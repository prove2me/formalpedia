-- Prove2me | solution 1 for Formalism.L2.Th1.H.UnitaryEighth_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:59.676791+00:00
-- url     : https://prove2.me/submissions/dda3e139-0677-4d08-a109-1d78f6a975a4

import Definitions.hex_68.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DiagIntegrable
import Definitions.hex_02.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SelfDualCovolumeProof
import Theorems.hex_46.hex_8d.Thm_Formalism_L2_Th1_H_UnitaryConstant_proof
import Theorems.hex_2b.hex_48.Thm_Formalism_L2_Th1_H_UnitaryEighth_of
import Theorems.hex_ee.hex_3d.Thm_Formalism_L2_Th1_H_UnitaryGauss_of
import Theorems.hex_3c.hex_93.Thm_Formalism_L2_Th1_H_gaussSumEighthPower
import Theorems.hex_d4.hex_f4.Thm_Formalism_L2_Th1_H_unitary_index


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
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : UnitaryEighth :=
  UnitaryEighth_of UnitaryConstant_proof (UnitaryGauss_of gaussSumEighthPower) unitary_index
end Formalism.L2.Th1.H
