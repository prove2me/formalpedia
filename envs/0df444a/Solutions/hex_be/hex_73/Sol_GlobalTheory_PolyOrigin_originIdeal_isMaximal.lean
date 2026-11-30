-- Prove2me | solution 1 for GlobalTheory.PolyOrigin.originIdeal_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:28.21082+00:00
-- url     : https://prove2.me/submissions/ebf9afe0-32a0-475a-8ce7-39325c2970ab

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOrigin
import Definitions.hex_60.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleIntersectionSymmetry
import Theorems.hex_97.hex_6e.Thm_GlobalTheory_PolyOrigin_originIdeal_eq_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyOrigin
namespace GlobalTheory.PolyOrigin
theorem _root_.solution (T : Type) [CommRing T] [IsLocalRing T] :
    (GlobalTheory.KeyOriginCut.originIdeal T).IsMaximal := by
  rw [originIdeal_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (fun a => ⟨Polynomial.C a, by simp⟩)
end GlobalTheory.PolyOrigin
