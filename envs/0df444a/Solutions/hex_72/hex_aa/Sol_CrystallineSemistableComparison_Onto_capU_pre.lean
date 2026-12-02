-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.capU_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:07:53.981075+00:00
-- url     : https://prove2.me/submissions/780a4b89-e6b6-460b-9b1d-5617e53a8ad3

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Theorems.hex_f8.hex_51.Thm_CrystallineSemistableComparison_Onto_capU_eq
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hSL : SiteLaws) {K : Type} [CommRing K] {Z Y : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
    (π : Y ⟶ Z) {ι : Type} [DecidableEq ι] (f : ι → Z.Opens) (S : Finset ι) (hS : S.Nonempty) :
    capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ f o)) S = inU (π ≫ q) (π ⁻¹ᵁ S.inf f) := by
  funext T
  apply propext
  have hp := fun V => (hSL K Z Z Y q (𝟙 Z) π).2.2.2.2.1 V T
  have e := congrFun (capU_eq hSL q f S hS) ((smS π rfl).G.obj T)
  rw [hp, ← e]
  simp only [capU, hp]
end CrystallineSemistableComparison.Onto
