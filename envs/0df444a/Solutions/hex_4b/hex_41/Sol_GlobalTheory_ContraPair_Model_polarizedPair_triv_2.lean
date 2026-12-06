-- Prove2me | solution 2 for GlobalTheory.ContraPair.Model.polarizedPair_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:47:29.089848+00:00
-- url     : https://prove2.me/submissions/ee97fbe0-402e-43d0-a043-c614fdc3de90

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_a2.hex_5b.Thm_GlobalTheory_ContraPair_Model_polarizedPair_line_iff
import Theorems.hex_39.hex_fc.Thm_GlobalTheory_GalOfCusp_isPolarized_triv
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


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
theorem _root_.solution : PolarizedPair (CuspSub.triv L (le_refl 1)) (quadChar L ^ 1) := by
  have h := (polarizedPair_line_iff (L := L) (le_refl 1) 1 (quadChar L ^ 1)).2
  rw [line, CuspSub.twist_one] at h
  exact h isPolarized_triv.1
end GlobalTheory.ContraPair.Model
