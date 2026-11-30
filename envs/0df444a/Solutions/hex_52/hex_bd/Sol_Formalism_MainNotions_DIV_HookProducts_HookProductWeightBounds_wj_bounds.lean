-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.wj_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:29.968815+00:00
-- url     : https://prove2.me/submissions/cf51e8b8-803f-474f-8c6b-ac04160dc903

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Theorems.hex_ca.hex_ba.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_e_bounds
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L) (hEta : SizeEta L)
    (j : ℕ) (τ : D.what₂.Tau) :
    0 ≤ wj D j τ ∧ wj D j τ ≤ 4 * Formalism.MainNotions.DIV.Proofs.szPol L ^ 5 * L.sc.b := by
  unfold wj
  split_ifs with h
  · exact e_bounds hN hK hLa hBot hEta τ ⟨j - 1, h⟩
  · have hP1 := one_le_szPol L
    have hb1 := one_le_b L
    exact ⟨le_rfl, by positivity⟩
end Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds
