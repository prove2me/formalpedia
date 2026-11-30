-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.surj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:18:18.645799+00:00
-- url     : https://prove2.me/submissions/1bd417fe-02f8-4576-9b90-2caa0a190294

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_f0.hex_31.Thm_GlobalTheory_CompanionTheory_ReesUp_pull_cls
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_CompanionTheory_ReesUp_pull_cocycle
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
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution (F : C ⥤ ModuleCat.{w} R) (G : C' ⥤ C) (j : ℕ) :
    SurjUpTo (1 : R) ((Mor.restrict F G).pull j) ↔
      ∀ b, d (G ⋙ F) j b = 0 → ∃ a, d F j a = 0 ∧ (Mor.restrict F G).pullC j a - b ∈ (cx (G ⋙ F)).B j := by
  constructor
  · intro h b hb
    obtain ⟨x, hx⟩ := h ((cx (G ⋙ F)).cls b hb)
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ j).1 x
    rw [one_smul, pull_cls F G j a ha (pull_cocycle F G j a ha)] at hx
    exact ⟨a, ha, ((CrystallineSemistableComparison.P.cls_surj _ j).2.2.1 _ _ _ _).1 hx⟩
  · intro h y
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ j).1 y
    obtain ⟨a, ha, hm⟩ := h b hb
    refine ⟨(cx F).cls a ha, ?_⟩
    rw [one_smul, pull_cls F G j a ha (pull_cocycle F G j a ha)]
    exact ((CrystallineSemistableComparison.P.cls_surj _ j).2.2.1 _ _ _ _).2 hm
end GlobalTheory.CompanionTheory.ReesUp
