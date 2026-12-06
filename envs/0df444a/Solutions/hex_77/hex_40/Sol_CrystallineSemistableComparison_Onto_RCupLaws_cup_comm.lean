-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.cup_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:41:22.849185+00:00
-- url     : https://prove2.me/submissions/3e96f2d7-3eea-4f9c-adda-46dc67695d63

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_2d.hex_38.Thm_CrystallineSemistableComparison_Onto_RCupLaws_key
import Theorems.hex_2d.hex_2f.Thm_CrystallineSemistableComparison_Onto_RCupLaws_cls_zsmul
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls
import Theorems.hex_3d.hex_f7.Thm_GlobalTheory_PrAcyc_key
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.Onto.RCupLaws
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
    (P : CH.Pairing F₁ F₂ F₃) (P' : CH.Pairing F₂ F₁ F₃) (hP : ∀ T x y, P'.μ T y x = P.μ T x y) {p q n : ℕ}
    (h : p + q = n) (h' : q + p = n) (x : CH.H F₁ p) (y : CH.H F₂ q) :
    P.cup h x y = (-1 : ℤ) ^ (p * q) • P'.cup h' y x := by
  obtain ⟨f, hf, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (CH.cx F₁) p).1 x
  obtain ⟨g, hg, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (CH.cx F₂) q).1 y
  obtain ⟨c1, e1⟩ := CrystallineSemistableComparison.P.cup_cls P h f g hf hg
  obtain ⟨c2, e2⟩ := CrystallineSemistableComparison.P.cup_cls P' h' g f hg hf
  rw [e1, e2]
  have hc3 : CH.d F₃ n ((-1 : ℤ) ^ (p * q) • P'.cupC h' g f) = 0 := by rw [map_zsmul, c2, smul_zero]
  refine Eq.trans ?_ (cls_zsmul (K := CH.cx F₃) _ _ c2 hc3)
  exact ((CrystallineSemistableComparison.P.cls_surj (CH.cx F₃) n).2.2.1 _ _ c1 hc3).2 (key P f g P' hP hf hg h h')
end CrystallineSemistableComparison.Onto.RCupLaws
