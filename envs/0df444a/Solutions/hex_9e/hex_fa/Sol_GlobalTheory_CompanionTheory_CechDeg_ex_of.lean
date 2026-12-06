-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechDeg.ex_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:31:06.043665+00:00
-- url     : https://prove2.me/submissions/c7dff800-84b1-4006-99fe-9abde33a23f9

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechDeg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w w'
universe u v
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
namespace GlobalTheory.CompanionTheory.CechDeg
theorem _root_.solution (F : C ⥤ ModuleCat.{w} R) {ι : Type} (U : ι → ObjectProperty C) (a : ℕ)
    (hvan : ∀ (p : ℕ) (i : Fin (p + 1) → ι) (j : ℕ), j < a → Subsingleton (HU F (capT U i) j)) :
    Ex (cechCC F U).dcx a := by
  intro p
  refine ⟨fun ha => ?_, fun q hq x hx => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    funext i
    have hzi : CH.d ((capT U i).ι ⋙ F) 0 (z i) = 0 := congrFun hz i
    have := hvan p i 0 ha
    have h0 : (CH.cx ((capT U i).ι ⋙ F)).cls (z i) hzi = 0 := Subsingleton.elim _ _
    exact (Submodule.mem_bot R).1 (((P.cls_surj _ 0).2.1 _ hzi).1 h0)
  · have hex : ∀ i, ∃ y, CH.d ((capT U i).ι ⋙ F) q y = x i := by
      intro i
      have hxi : CH.d ((capT U i).ι ⋙ F) (q + 1) (x i) = 0 := congrFun hx i
      have := hvan p i (q + 1) hq
      have h0 : (CH.cx ((capT U i).ι ⋙ F)).cls (x i) hxi = 0 := Subsingleton.elim _ _
      exact ((P.cls_surj _ (q + 1)).2.1 _ hxi).1 h0
    choose y hy using hex
    exact ⟨y, funext hy⟩
end GlobalTheory.CompanionTheory.CechDeg
