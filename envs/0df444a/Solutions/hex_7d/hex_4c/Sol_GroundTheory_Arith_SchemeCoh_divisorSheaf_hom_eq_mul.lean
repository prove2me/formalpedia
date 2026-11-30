-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.divisorSheaf_hom_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:08.836277+00:00
-- url     : https://prove2.me/submissions/03c0fdbb-bfeb-4449-bac0-6afac7318dbb

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
import Theorems.hex_ea.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_WeilDivisor_exists_local_equation
import Theorems.hex_0e.hex_ed.Thm_GroundTheory_Arith_SchemeCoh_divisorSections_apply_eq
import Theorems.hex_ec.hex_78.Thm_GroundTheory_Arith_SchemeCoh_divisorSections_smul_apply
import Theorems.hex_88.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_principalDivisor_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {D E : WeilDivisor X} (φ : divisorSheaf D ⟶ divisorSheaf E) :
    ∃ c : X.functionField, ∀ (V : (Opens X)ᵒᵖ) (f : divisorSections D V.unop) (y : V.unop),
      ((φ.val.app V).hom f : divisorSections E V.unop).1 y = f.1 y * c := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, g, hxU, hg⟩ := WeilDivisor.exists_local_equation D x
  have hg' : ∀ Z : PrimeDivisor X, Z.point ∈ U → Z.ord (g : X.functionField) = D Z :=
    fun Z hZ => (principalDivisor_apply g Z).symm.trans (hg Z hZ)
  set s := localBasis D U g hg'
  set t : divisorSections E U := (φ.val.app (op U)).hom s
  refine ⟨t.1 ⟨x, hxU⟩ * g, fun V f y => ?_⟩
  obtain ⟨w, hwV, hwU⟩ := nonempty_preirreducible_inter V.unop.isOpen U.isOpen ⟨y.1, y.2⟩ ⟨x, hxU⟩
  set W : X.Opens := V.unop ⊓ U
  have hWU : W ≤ U := inf_le_right
  have hWV : W ≤ V.unop := inf_le_left
  obtain ⟨r, hr⟩ := (localBasis_bijective D U g hg' W hWU).2
    (divisorSectionsRes D hWV f)
  have hnat := PresheafOfModules.naturality_apply φ.val (homOfLE hWV).op f
  have hnat' := PresheafOfModules.naturality_apply φ.val (homOfLE hWU).op s
  have hw : w ∈ W := ⟨hwV, hwU⟩
  have key : ((φ.val.app V).hom f : divisorSections E V.unop).1 ⟨w, hwV⟩ =
      f.1 ⟨w, hwV⟩ * (t.1 ⟨x, hxU⟩ * g) := by
    have e1 := congrArg (fun m : divisorSections E W => m.1 ⟨w, hw⟩) hnat
    have e2 := congrArg (fun m : divisorSections D W => m.1 ⟨w, hw⟩) hr
    change ((φ.val.app (op W)).hom (divisorSectionsRes D hWV f)).1 ⟨w, hw⟩ =
      ((φ.val.app V).hom f).1 ⟨w, hwV⟩ at e1
    change sectionValue W ⟨w, hw⟩ r * ((g⁻¹ : (X.functionField)ˣ) : X.functionField) =
      f.1 ⟨w, hwV⟩ at e2
    have e3 := congrArg (fun m : divisorSections E W => m.1 ⟨w, hw⟩) hnat'
    change ((φ.val.app (op W)).hom (divisorSectionsRes D hWU s)).1 ⟨w, hw⟩ = t.1 ⟨w, hwU⟩ at e3
    have hr' : r • divisorSectionsRes D hWU s = divisorSectionsRes D hWV f := hr
    let ψ : divisorSections D W → divisorSections E W := fun m => (φ.val.app (op W)).hom m
    have hlin : ψ (r • divisorSectionsRes D hWU s) = r • ψ (divisorSectionsRes D hWU s) :=
      (φ.val.app (op W)).hom.map_smul r _
    have hg0 : (g : X.functionField) ≠ 0 := g.ne_zero
    calc ((φ.val.app V).hom f : divisorSections E V.unop).1 ⟨w, hwV⟩
        = ((φ.val.app (op W)).hom (divisorSectionsRes D hWV f) : divisorSections E W).1
            ⟨w, hw⟩ := e1.symm
      _ = (ψ (r • divisorSectionsRes D hWU s)).1 ⟨w, hw⟩ := by rw [hr']
      _ = (r • ψ (divisorSectionsRes D hWU s)).1 ⟨w, hw⟩ := by rw [hlin]
      _ = sectionValue W ⟨w, hw⟩ r * t.1 ⟨w, hwU⟩ := by
            rw [divisorSections_smul_apply, e3]
      _ = sectionValue W ⟨w, hw⟩ r * t.1 ⟨x, hxU⟩ := by
            rw [divisorSections_apply_eq E t ⟨w, hwU⟩ ⟨x, hxU⟩]
      _ = f.1 ⟨w, hwV⟩ * (t.1 ⟨x, hxU⟩ * g) := by
            rw [← e2, Units.val_inv_eq_inv_val]
            field_simp
  have h1 := divisorSections_apply_eq E ((φ.val.app V).hom f : divisorSections E V.unop) y
    ⟨w, hwV⟩
  rw [h1, key, divisorSections_apply_eq D f ⟨w, hwV⟩ y]
end GroundTheory.Arith.SchemeCoh
