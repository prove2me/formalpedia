-- Prove2me | solution 1 for GroundTheory.Brauer.CrossedProduct.incl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:09:59.717705+00:00
-- url     : https://prove2.me/submissions/4e1635b1-0788-45cf-90d5-8e652eff1cf3

import Mathlib
import Definitions.hex_e2.hex_ee.Def_GroundTheory_Brauer_CrossedProduct
import Theorems.hex_62.hex_4f.Thm_GroundTheory_Brauer_CrossedProduct_incl_eq_smul_one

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
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
open GroundTheory.Brauer.CrossedProduct
variable {f : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ}
variable {hf : IsMulCocycle₂ f}
namespace GroundTheory.Brauer.CrossedProduct
theorem _root_.solution (a : L) (x : CrossedProduct hf) : incl a * x = a • x := by
  rw [incl_eq_smul_one, smul_mul_assoc, one_mul]
end GroundTheory.Brauer.CrossedProduct
