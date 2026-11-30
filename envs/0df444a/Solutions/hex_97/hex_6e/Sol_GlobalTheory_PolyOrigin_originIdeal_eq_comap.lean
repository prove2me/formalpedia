-- Prove2me | solution 1 for GlobalTheory.PolyOrigin.originIdeal_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:51.445527+00:00
-- url     : https://prove2.me/submissions/beccd5e5-4fbc-409f-9bdc-300bc2b72b5c

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOrigin
import Definitions.hex_60.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleIntersectionSymmetry
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_LocalStage_mem_originIdeal_iff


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
    GlobalTheory.KeyOriginCut.originIdeal T = (maximalIdeal T).comap (Polynomial.constantCoeff : Polynomial T →+* T) := by
  ext g
  rw [GlobalTheory.LocalStage.mem_originIdeal_iff, Ideal.mem_comap, Polynomial.constantCoeff_apply]
end GlobalTheory.PolyOrigin
