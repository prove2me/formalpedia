-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.inv_upperIn_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:52.651024+00:00
-- url     : https://prove2.me/submissions/0ef839ee-c982-4e7f-8480-885959b8e32e

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_Amp_RConj_isUnit_upper
import Theorems.hex_23.hex_80.Thm_GlobalTheory_Amp_RConj_upperIn_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution (β : Fin r → ℕ) (x : UTin β → ℂ) {a b : Fin r} (h : β a ≠ β b) : (upperIn β x)⁻¹ a b = 0 := by
  haveI : Invertible (upperIn β x) := Matrix.invertibleOfIsUnitDet _ (isUnit_upper _)
  have h1 : (upperIn β x).BlockTriangular β := fun i j hij => upperIn_ne β x (ne_of_gt hij)
  have h2 : (upperIn β x).BlockTriangular (fun i => OrderDual.toDual (β i)) :=
    fun i j hij => upperIn_ne β x (ne_of_lt (OrderDual.toDual_lt_toDual.mp hij))
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact Matrix.blockTriangular_inv_of_blockTriangular h2 (OrderDual.toDual_lt_toDual.mpr hlt)
  · exact Matrix.blockTriangular_inv_of_blockTriangular h1 hlt
end GlobalTheory.Amp.RConj
