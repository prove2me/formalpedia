-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.hl_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:47.329994+00:00
-- url     : https://prove2.me/submissions/6552bf5b-b3c5-41dc-8554-a45f4ec737fd

import Mathlib
import Definitions.hex_8f.hex_f9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_HeqOfEqCast
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight
import Theorems.hex_8a.hex_13.Thm_CrystallineSemistableComparison_AdicCoh_unitQ
import Theorems.hex_f8.hex_c8.Thm_CrystallineSemistableComparison_AdicCoh_ysys
import Theorems.hex_fc.hex_2e.Thm_CrystallineSemistableComparison_AdicCoh_neZero_pow
import Theorems.hex_76.hex_2c.Thm_CrystallineSemistableComparison_AdicCoh_top_cyclic
import Theorems.hex_da.hex_0e.Thm_CrystallineSemistableComparison_AdicGeo_inv_sch
import Theorems.hex_b2.hex_0a.Thm_CrystallineSemistableComparison_AdicGeo_prim_of_over
import Theorems.hex_f3.hex_56.Thm_CrystallineSemistableComparison_AdicGeo_unit_of_over
import Theorems.hex_1d.hex_64.Thm_CrystallineSemistableComparison_Adic_IsSys_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
variable (hI : ZIn) {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of (PadicAlgCl l))) [IsProper p]
include hI p
variable [IsIntegral Y] (d : ℕ) [SmoothOfRelativeDimension d p]
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (N : ℤ) (hN : N = 2 * d) : ∃ g : Hl l (sch.obj Y) N 0, ∀ x, ∃ c : ℤ_[l], x = c • g := by
  subst hN
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have := neZero_pow l 1
  obtain ⟨g, hg, hc⟩ := (ysys l hI p _ 0).cyclic (S := HlSub l (sch.obj Y) _ 0) (fun _ => Iff.rfl)
    (top_cyclic p d (l ^ 1) (unitQ l 1) hI (AdicGeo.prim_of_over p _) (AdicGeo.inv_sch _ (AdicGeo.unit_of_over p _)))
  refine ⟨⟨g, hg⟩, fun x => ?_⟩
  obtain ⟨c, e⟩ := hc x.1 x.2
  exact ⟨c, Subtype.ext e⟩
end CrystallineSemistableComparison.AdicCoh
