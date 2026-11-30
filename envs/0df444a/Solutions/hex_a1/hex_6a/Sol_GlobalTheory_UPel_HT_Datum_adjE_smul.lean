-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.adjE_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:41:01.568289+00:00
-- url     : https://prove2.me/submissions/be517c7e-b547-4ec7-8de1-508cdb9b4abf

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (q : ℚ) (g : Module.End ℚ D.VQ) : D.adjE (q • g) = q • D.adjE g :=
  D.end_ext fun x y => by simp only [D.EFQ_adjE_left, LinearMap.smul_apply, map_smul]
end Datum
end GlobalTheory.UPel.HT
