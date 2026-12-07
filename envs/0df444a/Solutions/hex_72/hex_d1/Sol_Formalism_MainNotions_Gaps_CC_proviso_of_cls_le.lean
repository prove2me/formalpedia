-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.proviso_of_cls_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:27.413486+00:00
-- url     : https://prove2.me/submissions/6592d45f-3719-4672-b71a-579c148f9685

import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Definitions.hex_54.hex_21.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Theorems.hex_e1.hex_7b.Thm_Formalism_MainNotions_Gaps_CC_proviso_of_cls
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0c.hex_77.Thm_Formalism_MainNotions_LinkB_proviso_mono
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
    (hDu : FactDuStar D) (hDs : FactDstar D) {C0 : ℝ} (hC : Real.exp 1 ≤ C0) : ChProviso_at L C0 :=
  LinkB.proviso_mono L (Real.exp_pos 1) hC (proviso_of_cls X L hr hDu hDs)
end Formalism.MainNotions.Gaps.CC
