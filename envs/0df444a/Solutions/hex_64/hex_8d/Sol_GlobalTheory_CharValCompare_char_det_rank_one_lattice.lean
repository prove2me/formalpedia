-- Prove2me | solution 1 for GlobalTheory.CharValCompare.char_det_rank_one_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:24:38.991701+00:00
-- url     : https://prove2.me/submissions/d6ec78db-b55d-4be7-96ad-f20ca453ae8a

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_6a.hex_a1.Thm_GlobalTheory_CharValCompare_detId_lat
import Theorems.hex_0c.hex_d0.Thm_GlobalTheory_CharValCompare_det_ideal_rank_one_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {X : Fields} (s : Seam D X) {χ : TaylorLogMetric.IdE D → ℂ}
variable {s}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (I : Submodule (𝓞 X.E) X.E) : CharacterValuation.chiDet s χ (lat1 I) = CharacterValuation.chiK s χ (pull s.iE.symm I) := by
  rw [CharacterValuation.chiDet, detId_lat, det_ideal_rank_one_lattice]
end GlobalTheory.CharValCompare
