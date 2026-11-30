-- Prove2me | solution 1 for GroundTheory.Brauer.BrauerGroup.relBrauer_le_relBrauer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:43:19.770602+00:00
-- url     : https://prove2.me/submissions/e2b9f4cd-ecf7-4254-9b2d-0e269ca54f3f

import Mathlib
import Definitions.hex_e2.hex_ee.Def_GroundTheory_Brauer_CrossedProduct
import Definitions.hex_cb.hex_d7.Def_GroundTheory_Brauer_CrossedProductSimple
import Definitions.hex_af.hex_65.Def_GroundTheory_Brauer_CrossedProductMaps
import Definitions.hex_06.hex_6c.Def_GroundTheory_Brauer_CrossedProductInj
import Definitions.hex_86.hex_e8.Def_GroundTheory_Brauer_CrossedProductTensor
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
import Definitions.hex_eb.hex_ae.Def_GroundTheory_Brauer_Inflation
import Theorems.hex_d3.hex_79.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_baseChange
import Theorems.hex_d3.hex_a0.Thm_GroundTheory_Brauer_BrauerGroup_mem_relBrauer_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open groupCohomology
universe u
open GroundTheory.Brauer.BrauerGroup
variable (K L L' : Type u) [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
  [Algebra L L'] [IsScalarTower K L L']
namespace GroundTheory.Brauer.BrauerGroup
theorem _root_.solution : relBrauer K L ≤ relBrauer K L' := by
  intro x hx
  rw [mem_relBrauer_iff] at hx ⊢
  rw [← baseChange_baseChange K L L', hx, map_one]
end GroundTheory.Brauer.BrauerGroup
