-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.proviso_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:03.537164+00:00
-- url     : https://prove2.me/submissions/25efbee5-8dd8-4cf4-8117-b919417ea7f6

import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Definitions.hex_54.hex_21.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Theorems.hex_72.hex_d1.Thm_Formalism_MainNotions_Gaps_CC_proviso_of_cls_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.MainNotions.StandardLattice Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {D : D7}
namespace Formalism.MainNotions.Gaps.CC
theorem _root_.solution (X : ClsTie D) (L : SizeData₂ D)
    (hr : ∀ u, D.duS u = Nat.card ((D.mem u).C.cls 0) * FR.fibreDim (D.hcW u))
    (hDu : FactDuStar D) (hDs : FactDstar D) : ChProviso_at L 3 :=
  proviso_of_cls_le X L hr hDu hDs (by have := Real.exp_one_lt_d9; linarith)
end Formalism.MainNotions.Gaps.CC
