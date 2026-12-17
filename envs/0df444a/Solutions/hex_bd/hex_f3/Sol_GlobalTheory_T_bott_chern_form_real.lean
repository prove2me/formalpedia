-- Prove2me | solution 1 for GlobalTheory.T.bott_chern_form_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:06.978055+00:00
-- url     : https://prove2.me/submissions/47174599-e597-4861-8ac1-4ab19d75ce14

import Mathlib
import Definitions.hex_6f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormReal
import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_60.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormRealStatement
import Theorems.hex_74.hex_e3.Thm_GlobalTheory_BcUnique_isRealForm_bcFld


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n r s : ℕ} (A : HolAtlas M n) (T : HermSeq A r s), A.IsRealForm 1 (bcFld T) := by
  first | exact @GlobalTheory.BcUnique.isRealForm_bcFld | exact GlobalTheory.BcUnique.isRealForm_bcFld | (intros; apply GlobalTheory.BcUnique.isRealForm_bcFld <;> assumption)
end _root_.GlobalTheory.T
