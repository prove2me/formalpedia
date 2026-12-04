-- Prove2me | solution 1 for Formalism.L2.SG.lowerTriangularModel.low_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:22:54.04269+00:00
-- url     : https://prove2.me/submissions/6a80a62d-e003-4694-9cf0-304a6b91ea85

import Definitions.hex_a1.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShearMp
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Theorems.hex_2b.hex_cd.Thm_Formalism_L2_SG_lowerTriangularModel_low_diag
import Theorems.hex_c2.hex_20.Thm_Formalism_L2_SG_lowerTriangularModel_low_bt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.lowerTriangularModel
variable {m : ℕ} (w : Equiv.Perm (Fin m))
local notation "L" => Formalism.FourierDecayAlt.P.Dx2.Rad.low w
namespace Formalism.L2.SG.lowerTriangularModel
theorem _root_.solution (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) : (L y).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (low_bt w y)]
  exact Finset.prod_eq_one fun i _ => low_diag w y i
end Formalism.L2.SG.lowerTriangularModel
