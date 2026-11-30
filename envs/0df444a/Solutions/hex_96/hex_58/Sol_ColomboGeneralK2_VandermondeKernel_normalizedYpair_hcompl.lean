-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.normalizedYpair_hcompl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:44.817797+00:00
-- url     : https://prove2.me/submissions/d412e241-46ab-48a8-9efc-ae3eba16b343

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_cc.hex_4b.Thm_ColomboGeneralK2_VandermondeKernel_naturalReindexedX_Xpair_normalized
import Theorems.hex_23.hex_7e.Thm_ColomboGeneralK2_VandermondeKernel_naturalReindexedY_normalizedYpair_normalized
import Theorems.hex_e7.hex_6c.Thm_ColomboGeneralK2_VandermondeKernel_det_vandermondeBlock
import Theorems.hex_1e.hex_3c.Thm_ColomboGeneralK2_p4_hcompl_of_natural_normalized


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K) :
    ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      ColomboGeneralK2.selectedPairDetFinset (Xpair m x) S =
        vandermondeProduct m x *
          ColomboGeneralK2.selectedPairDetFinset (m := 2)
            (normalizedYpair m x) Sᶜ := by
  exact ColomboGeneralK2.p4_hcompl_of_natural_normalized
    (Xpair m x) (normalizedYpair m x)
    (vandermondeBlock m x) (kernelLowBlock m x)
    (naturalReindexedX_Xpair_normalized m x)
    (naturalReindexedY_normalizedYpair_normalized m x)
    (vandermondeProduct m x) (det_vandermondeBlock m x)
end ColomboGeneralK2.VandermondeKernel
