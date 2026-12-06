-- Prove2me | solution 2 for GlobalTheory.ContraPair.Model.dualIsConj_line_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:45.849865+00:00
-- url     : https://prove2.me/submissions/f586dbfe-4bc2-4aec-8d6a-0deb4ca8edc2

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_29.hex_95.Thm_GlobalTheory_ContraPair_Model_dualIsConjBy_line_iff
import Theorems.hex_52.hex_38.Thm_GlobalTheory_ContraPair_dualIsConjBy_one
import Theorems.hex_66.hex_fb.Thm_GlobalTheory_GalOfCusp_isConjDualBy_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.ContraPair.Model
theorem _root_.solution (ha : a ≤ 1) (μ : HChar L) : DualIsConj (line ha μ) ↔ (line ha μ).IsCsd := by
  rw [← dualIsConjBy_one, dualIsConjBy_line_iff, isConjDualBy_one]
end GlobalTheory.ContraPair.Model
