-- Prove2me | solution 1 for P2M_GlobalTheory_Et_mk__comp_cupExt_3d58f73f897c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:53:37.181731+00:00
-- url     : https://prove2.me/submissions/952c5ee3-d51d-417a-ba43-35e1cbecf811

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify
import Theorems.hex_77.hex_cc.Thm_GlobalTheory_Et_freeDiag_naturality
import Theorems.hex_b6.hex_68.Thm_GlobalTheory_ChangeRing_mapExactFunctor_natTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [instance] FlatCoef.preservesFiniteLimits_tensorRight
variable [FlatCoef R]
namespace GlobalTheory.Et
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) {i j n : ℕ} (h : i + j = n) (a : HS R (coef R) i Y)
    (b : HS R (coef R) j Y) :
    (Abelian.Ext.mk₀ ((freeOn R).map f)).comp (cupExt R Y h a b) (zero_add n) =
      cupExt R X h ((Abelian.Ext.mk₀ ((freeOn R).map f)).comp a (zero_add i))
        ((Abelian.Ext.mk₀ ((freeOn R).map f)).comp b (zero_add j)) := by
  simp only [cupExt]
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀_assoc, freeDiag_naturality,
    ← Abelian.Ext.mk₀_comp_mk₀_assoc]
  congr 1
  rw [Abelian.Ext.comp_assoc _ _ _ (zero_add j) (show j + i = n by omega) (by omega),
    Abelian.Ext.comp_assoc_of_third_deg_zero, ← Abelian.Ext.comp_assoc_of_second_deg_zero]
  have hτ := GlobalTheory.ChangeRing.mapExactFunctor_natTrans.{1, 1} (tensorLeft ((freeOn R).obj X))
    (tensorLeft ((freeOn R).obj Y)) ((tensoringLeft (Shv R)).map ((freeOn R).map f)) j b
  erw [hτ]
  rw [Abelian.Ext.comp_assoc _ _ _ (zero_add j) (show j + i = n by omega) (by omega), Abelian.Ext.mk₀_comp_mk₀_assoc]
  congr 2
  exact MonoidalCategory.tensorHom_def' (C := Shv R) ((freeOn R).map f) ((freeOn R).map f)
end GlobalTheory.Et
