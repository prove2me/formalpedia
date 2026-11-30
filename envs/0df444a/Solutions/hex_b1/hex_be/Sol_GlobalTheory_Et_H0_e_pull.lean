-- Prove2me | solution 1 for GlobalTheory.Et.H0.e_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:57:51.662604+00:00
-- url     : https://prove2.me/submissions/ba636c9d-92d3-4705-8917-6b0382dfe566

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_Et_H0_yonedaAdd_naturality_left
import Theorems.hex_b0.hex_8a.Thm_P2M_GlobalTheory_Et_H0_addEquiv__pull_f6c129293f46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.H0
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et.H0
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) (x : H R 0 Y) :
    e R X (pull R 0 f x) = (e R Y x).comp f.base.hom := by
  change AddEquiv.ulift ((((isoSheafify _ (sh R)).app (op X)).symm.toLinearEquiv)
      (yonedaAdd R X (coef R).obj ((sheafificationAdjunction _ _).homEquiv _ _
        (Abelian.Ext.addEquiv₀ (X := (freeOn R).obj X) (Y := coef R) (pull R 0 f x))))) =
    (AddEquiv.ulift ((((isoSheafify _ (sh R)).app (op Y)).symm.toLinearEquiv)
      (yonedaAdd R Y (coef R).obj ((sheafificationAdjunction _ _).homEquiv _ _
        (Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R) x))))).comp f.base.hom
  rw [addEquiv₀_pull]
  change AddEquiv.ulift ((((isoSheafify _ (sh R)).app (op X)).symm.toLinearEquiv)
      (yonedaAdd R X (coef R).obj ((sheafificationAdjunction _ _).homEquiv _ _
        ((presheafToSheaf _ _).map (Functor.whiskerRight (uliftYoneda.{1}.map f) (ModuleCat.free (ULift.{1} R))) ≫
          Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R) x)))) = _
  have hn := (sheafificationAdjunction Scheme.proetaleTopology.{0} (ModuleCat.{1} (ULift.{1} R))).homEquiv_naturality_left
    (Functor.whiskerRight (uliftYoneda.{1}.map f) (ModuleCat.free (ULift.{1} R)))
    (Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R) x)
  erw [hn, yonedaAdd_naturality_left]
  generalize yonedaAdd R Y (coef R).obj ((sheafificationAdjunction _ _).homEquiv _ _
        (Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R) x)) = z
  have := NatTrans.naturality_apply (isoSheafify _ (sh R)).inv f.op z
  change AddEquiv.ulift ((isoSheafify _ (sh R)).inv.app (op X) ((coef R).obj.map f.op z)) =
    (AddEquiv.ulift ((isoSheafify _ (sh R)).inv.app (op Y) z)).comp f.base.hom
  erw [this]
  rfl
end GlobalTheory.Et.H0
