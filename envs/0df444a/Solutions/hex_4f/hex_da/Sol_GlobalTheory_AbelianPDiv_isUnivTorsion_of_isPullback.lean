-- Prove2me | solution 1 for GlobalTheory.AbelianPDiv.isUnivTorsion_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:18.24766+00:00
-- url     : https://prove2.me/submissions/d7d68711-67b0-4984-bf64-c3447f24e82f

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Theorems.hex_ec.hex_0b.Thm_GlobalTheory_AbelianPDiv_one_left
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5f.hex_2b.Thm_GlobalTheory_MulUnramified_comp_mulN
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R]
namespace GlobalTheory.AbelianPDiv
theorem _root_.solution (y : SpAlg O R ⟶ A)
    (h : IsPullback y.left (spMap (algebraMap O R)) (mulN A N).left η[A].left) :
    IsUnivTorsion N y := by
  have key : ∀ (B : Type) [CommRing B] [Algebra O B] (z : SpAlg O B ⟶ A), z ^ N = 1 ↔
      z.left ≫ (mulN A N).left = spMap (algebraMap O B) ≫ η[A].left := fun B _ _ z => by
    rw [← Over.comp_left, GrpTangent.comp_mulN, ← one_left]
    exact ⟨congrArg _, Over.OverMorphism.ext⟩
  refine ⟨(key R y).2 h.w, fun B _ _ z hz => ?_⟩
  have hw := (key B z).1 hz
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (R := .of R) (S := .of B) (h.lift _ _ hw)
  have hc : CommRingCat.ofHom (algebraMap O R) ≫ χ = CommRingCat.ofHom (algebraMap O B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hχ]
    exact h.lift_snd _ _ hw
  refine ⟨⟨χ.hom, fun r => congr(($hc).hom r)⟩, Over.OverMorphism.ext ?_, fun φ hφ => ?_⟩
  · change Spec.map χ ≫ y.left = z.left
    rw [hχ]
    exact h.lift_fst _ _ hw
  · have h₅ : spMap (φ : R →+* B) = Spec.map χ := by
      rw [hχ]
      refine h.hom_ext ?_ ?_
      · exact (congrArg Over.Hom.left hφ).trans (h.lift_fst _ _ hw).symm
      · exact (Over.w (spOver φ)).trans (h.lift_snd _ _ hw).symm
    have h₆ := Spec.map_injective h₅
    exact AlgHom.ext fun a => congr(($h₆).hom a)
end GlobalTheory.AbelianPDiv
