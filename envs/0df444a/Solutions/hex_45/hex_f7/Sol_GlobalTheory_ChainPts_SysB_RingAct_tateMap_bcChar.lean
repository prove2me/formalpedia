-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.RingAct.tateMap_bcChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:57:41.311699+00:00
-- url     : https://prove2.me/submissions/19d39f76-2ea3-4901-92be-570ad9085515

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_79.hex_5d.Thm_GlobalTheory_ThetaCoord_char_ext
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H : PDivGroup p O}
variable (O' : Type) [CommRing O'] [Algebra O O']
namespace GlobalTheory.ChainPts.SysB.RingAct
theorem _root_.solution (f : G ⟶ H) (χ : H.dual.Tate) :
    tateMap _ _ O' (dualHom _ _ (PDivGroup.baseChangeMap O' f)) (bcChar O' χ) = bcChar O' (tateMap _ _ O (dualHom G H f) χ) :=
  char_ext fun n => by
    rw [charElem_tateMap, charElem_bcChar, charElem_bcChar, charElem_tateMap]
    rfl
end GlobalTheory.ChainPts.SysB.RingAct
