-- Prove2me | solution 2 for GlobalTheory.ContraPair.Model.polarizedPair_line_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:48.489662+00:00
-- url     : https://prove2.me/submissions/baef3824-76b7-4698-8ed1-7664eadbf6ba

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_29.hex_95.Thm_GlobalTheory_ContraPair_Model_dualIsConjBy_line_iff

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
theorem _root_.solution (ha : a ≤ 1) (μ : HChar L) (χ : HChar (maximalRealSubfield L)) :
    PolarizedPair (line ha μ) χ ↔ IsPolarized (line ha μ) χ :=
  ⟨fun h => ⟨h.sign, (dualIsConjBy_line_iff ha μ _).1 h.dual⟩, fun h => ⟨h.sign, (dualIsConjBy_line_iff ha μ _).2 h.dual⟩⟩
end GlobalTheory.ContraPair.Model
