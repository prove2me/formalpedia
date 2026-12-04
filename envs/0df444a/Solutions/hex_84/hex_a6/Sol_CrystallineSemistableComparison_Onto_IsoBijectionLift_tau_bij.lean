-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.IsoBijectionLift.tau_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:54.285318+00:00
-- url     : https://prove2.me/submissions/698b8d9c-00e9-43ec-baa7-734833671f8c

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.IsoBijectionLift
variable {K : Type} [CommRing K] {Z Y : Scheme.{0}}
variable (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)]
variable (q : Z ⟶ Spec (CommRingCat.of K))
variable (V : Z.Opens) (hV : V ≤ U)
namespace CrystallineSemistableComparison.Onto.IsoBijectionLift
theorem _root_.solution (a : ℕ) (T : Thick (smFun Y (π ≫ q))) : Function.Bijective ((morG π rfl a).τ T) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have := congrArg Subtype.val hxy
    exact Subtype.ext this
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
    exact ⟨⟨Ideal.Quotient.mk _ z, Ideal.mem_map_of_mem _ hz⟩, rfl⟩
end CrystallineSemistableComparison.Onto.IsoBijectionLift
