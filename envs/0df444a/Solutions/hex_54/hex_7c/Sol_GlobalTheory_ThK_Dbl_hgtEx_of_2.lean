-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.hgtEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:16.412277+00:00
-- url     : https://prove2.me/submissions/2f9bd732-dc1d-4027-9109-2dab96f85ec2

import Mathlib
import Definitions.hex_f5.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtExA
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Theorems.hex_e4.hex_1a.Thm_GlobalTheory_ThK_Dbl_Hgt_hgtEx_core
import Theorems.hex_e7.hex_32.Thm_GlobalTheory_ThK_Dbl_Hgt_isStab2_stab2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hK : Stab2Cpt) : HgtEx := fun F E _ _ _ _ _ σ B n Y r s hB hY =>
  hgtEx_core hB hY (hK F E σ B n Y r s hB hY _ (isStab2_stab2 B))
end GlobalTheory.ThK.Dbl
