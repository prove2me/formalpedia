-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.exists_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:18:16.150101+00:00
-- url     : https://prove2.me/submissions/2848acf9-c8eb-4e13-b9f1-3ff4ffd0ba75

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution {V F R A : Type} [CommRing V] [CommRing F] [Algebra V F] [CommRing R] [CommRing A]
    (g : R →+* A) (hg : g.Finite) (φ : R →+* V) (ψ : A →+* F) (h : ∀ r, ψ (g r) = algebraMap V F (φ r)) :
    ∃ s : Finset F, (∀ x ∈ s, IsIntegral V x) ∧ ∀ W : Subalgebra V F, (∀ x ∈ s, x ∈ W) → ∀ a, ψ a ∈ W := by
  classical
  letI := g.toAlgebra
  have : Module.Finite R A := hg
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := A)
  refine ⟨t.image ψ, fun x hx => ?_, fun W hW a => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Algebra.IsIntegral.isIntegral (R := R) a).map_of_comp_eq φ ψ (RingHom.ext fun r => (h r).symm)
  · have ha : a ∈ Submodule.span R (t : Set A) := ht ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, map_mul]
      exact W.mul_mem (by rw [show algebraMap R A r = g r from rfl, h]; exact W.algebraMap_mem _) hx
end GlobalTheory.ArcPointDescent
