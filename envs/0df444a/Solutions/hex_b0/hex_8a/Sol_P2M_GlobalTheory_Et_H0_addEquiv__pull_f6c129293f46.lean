-- Prove2me | solution 1 for P2M_GlobalTheory_Et_H0_addEquiv__pull_f6c129293f46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:25.8468+00:00
-- url     : https://prove2.me/submissions/1293fa12-b8ac-482b-a109-099f60ab003f

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft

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
    Abelian.Ext.addEquiv₀ (X := (freeOn R).obj X) (Y := coef R) (pull R 0 f x) =
      (freeOn R).map f ≫ Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R) x := by
  obtain ⟨φ, rfl⟩ := (Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R)).symm.surjective x
  change Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀ ((freeOn R).map f)).comp (Abelian.Ext.addEquiv₀.symm φ) (zero_add 0)) = _
  rw [AddEquiv.apply_symm_apply, Abelian.Ext.addEquiv₀_symm_apply, Abelian.Ext.mk₀_comp_mk₀]
  exact Abelian.Ext.addEquiv₀.apply_symm_apply _
end GlobalTheory.Et.H0
