-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_three_8d1232dbae4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:14.013901+00:00
-- url     : https://prove2.me/submissions/e8a4ed04-66e9-401e-8729-dc5537fc1a01

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_17.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rankY_pos_aba38cdd2668
import Theorems.hex_02.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_perNZ_inner_390e0487b2f7
import Theorems.hex_42.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__NZ_key3_709b2fcf41b1
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Formalism.MainNotions.CayleySignature.ThetaUnfoldingFreeData D (thetaG D) := fun P _ μ _ j hj φ' Φ' _ _ _ F _ hN => by
  obtain ⟨Φ, hΦ⟩ := key3 D ((tow D P.t).Xs (j + 1)) ((tow D P.t).Ys j) (rankY_pos D P.t j hj.le) Φ' φ' F
    (perNZ_inner D hN)
  refine ⟨Φ, trivial, trivial, fun G hG => Or.inl ⟨hj, PUnit.unit, PUnit.unit, ?_⟩⟩
  have hG' : (G.1 : HG D) = thG D ((tow D P.t).Ys j) Φ F := hG
  show inner ℂ (cj (HG D) (φ'.1 : HG D)) (G.1 : HG D) ≠ 0
  rw [hG']
  exact hΦ
end Formalism.BasicNotions.Examples₂.NZ
