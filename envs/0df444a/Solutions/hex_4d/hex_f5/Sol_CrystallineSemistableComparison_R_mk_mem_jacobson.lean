-- Prove2me | solution 1 for CrystallineSemistableComparison.R.mk_mem_jacobson
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:14.079412+00:00
-- url     : https://prove2.me/submissions/5bbe85e3-01a6-45b3-bf7c-4f43b663e995

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
namespace CrystallineSemistableComparison.R
theorem _root_.solution {ϖ : S} (h : ϖ ∈ (⊥ : Ideal S).jacobson) (I : Ideal S) :
    Ideal.Quotient.mk I ϖ ∈ (⊥ : Ideal (S ⧸ I)).jacobson := by
  rw [Ideal.mem_jacobson_bot] at h ⊢
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simpa using (h y).map (Ideal.Quotient.mk I)
end CrystallineSemistableComparison.R
