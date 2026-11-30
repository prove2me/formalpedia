-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveMV.van_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:00.522591+00:00
-- url     : https://prove2.me/submissions/8452c6e3-c989-448b-8f3a-0e7754f7cba9

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Theorems.hex_2e.hex_f1.Thm_GlobalTheory_CompanionTheory_CosieveMV_pull_extZ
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
theorem _root_.solution {W : ObjectProperty C} (hW : Cosieve W) (j : ℕ)
    (hs : Subsingleton (HU F W j)) : Van F W j := by
  intro x hx
  have hz : CrystallineSemistableComparison.CH.d (W.ι ⋙ F) j ((CrystallineSemistableComparison.CH.Mor.restrict F W.ι).pullC j x) = 0 := by
    rw [CrystallineSemistableComparison.CH.Mor.d_pullC]
    funext t
    exact hx (t ⋙ W.ι) (t.obj 0).property
  have hB := ((CrystallineSemistableComparison.P.cls_surj (CrystallineSemistableComparison.CH.cx (W.ι ⋙ F)) j).2.1 _ hz).1 (Subsingleton.elim _ _)
  cases j with
  | zero =>
    intro s h
    have e : (CrystallineSemistableComparison.CH.Mor.restrict F W.ι).pullC 0 x = 0 := hB
    exact congrFun e (liftCh hW s h)
  | succ j =>
    obtain ⟨y, hy⟩ := hB
    refine ⟨extZ hW y, fun s h => ?_⟩
    have e : (CrystallineSemistableComparison.CH.Mor.restrict F W.ι).pullC (j + 1) x =
        (CrystallineSemistableComparison.CH.Mor.restrict F W.ι).pullC (j + 1) (CrystallineSemistableComparison.CH.d F j (extZ hW y)) := by
      rw [← CrystallineSemistableComparison.CH.Mor.d_pullC, pull_extZ]
      exact hy.symm
    exact congrFun e (liftCh hW s h)
end GlobalTheory.CompanionTheory.CosieveMV
