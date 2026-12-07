-- Prove2me | solution 2 for GlobalTheory.T.polarisedIso_commutes_fieldAutomorphism_of_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:51:48.374144+00:00
-- url     : https://prove2.me/submissions/d4132a6e-77fa-4433-b133-bb47c20c5834

import Mathlib
import Definitions.hex_33.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisedIsoCommutesFieldAutomorphismOfTorsion
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisedIsoCommutesFieldAutomorphismOfTorsionStatement
import Theorems.hex_2e.hex_71.Thm_GlobalTheory_SerreTwist_whisker_comp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → ∀ (S : Scheme.{0}) (P P' : PolAV S) (C : Type) [Field C] [IsAlgClosed C] (t : Sp C ⟶ S) (φ : Over.mk t ⊗ P.A ≅ Over.mk t ⊗ P'.A), φ.hom ≫ fst _ _ = fst _ _ → lift (𝟙 (Over.mk t)) (1 : Over.mk t ⟶ P.A) ≫ φ.hom ≫ snd _ _ = 1 → LBIso (P.L.pull (snd (Over.mk t) P.A).left) (P'.L.pull (φ.hom ≫ snd (Over.mk t) P'.A).left) → ∀ k : ℕ, 3 ≤ k → (k : C) ≠ 0 → ∀ s : Over.mk t ≅ Over.mk t, (∀ x : Over.mk t ⟶ P.A, x ^ k = 1 → lift (𝟙 (Over.mk t)) (s.hom ≫ x) ≫ φ.hom ≫ snd _ _ = s.hom ≫ lift (𝟙 (Over.mk t)) x ≫ φ.hom ≫ snd _ _) → s.hom ▷ P.A ≫ φ.hom ≫ snd _ _ = φ.hom ≫ snd _ _ := by
  first | exact @GlobalTheory.SerreTwist.whisker_comp_eq | exact GlobalTheory.SerreTwist.whisker_comp_eq | (intros; apply GlobalTheory.SerreTwist.whisker_comp_eq <;> assumption)
end _root_.GlobalTheory.T
