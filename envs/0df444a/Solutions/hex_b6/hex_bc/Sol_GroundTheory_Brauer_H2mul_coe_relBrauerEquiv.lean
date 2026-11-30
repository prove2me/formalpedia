-- Prove2me | solution 1 for GroundTheory.Brauer.H2mul.coe_relBrauerEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T09:46:20.194071+00:00
-- url     : https://prove2.me/submissions/e22cd33f-0468-4de2-8a2b-658550830cff

import Mathlib
import Definitions.hex_e2.hex_ee.Def_GroundTheory_Brauer_CrossedProduct
import Definitions.hex_cb.hex_d7.Def_GroundTheory_Brauer_CrossedProductSimple
import Definitions.hex_af.hex_65.Def_GroundTheory_Brauer_CrossedProductMaps
import Definitions.hex_06.hex_6c.Def_GroundTheory_Brauer_CrossedProductInj
import Definitions.hex_86.hex_e8.Def_GroundTheory_Brauer_CrossedProductTensor
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
import Definitions.hex_70.hex_a9.Def_GroundTheory_Brauer_CrossedProductIso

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
open TensorProduct Module groupCohomology
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
open GroundTheory.Brauer.H2mul
namespace GroundTheory.Brauer.H2mul
theorem _root_.solution (x : H2mul (L ≃ₐ[K] L) Lˣ) :
    (relBrauerEquiv K L x : BrauerGroup.{u, u} K) = toBrauer K L x := rfl
end GroundTheory.Brauer.H2mul
