-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveMV.subsingleton_of_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:11.854026+00:00
-- url     : https://prove2.me/submissions/9f299ed6-8ca1-4490-81d4-8ad0d9cf752b

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveMV
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F}
namespace GlobalTheory.CompanionTheory.CosieveMV
theorem _root_.solution {W : ObjectProperty C} (hW : ∀ T, W T) {j : ℕ} (h : Van F W j) :
    Subsingleton (CrystallineSemistableComparison.CH.H F j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ j).1 x
  refine ((CrystallineSemistableComparison.P.cls_surj _ j).2.1 a ha).2 ?_
  have hc := h a fun s _ => congrFun ha s
  cases j with
  | zero => exact funext fun s => hc s (hW _)
  | succ j =>
    obtain ⟨y, hy⟩ := hc
    exact ⟨y, funext fun s => (hy s (hW _)).symm⟩
end GlobalTheory.CompanionTheory.CosieveMV
