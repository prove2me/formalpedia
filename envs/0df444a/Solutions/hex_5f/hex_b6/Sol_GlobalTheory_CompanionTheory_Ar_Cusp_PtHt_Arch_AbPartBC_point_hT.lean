-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC.point_hT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:43.3449+00:00
-- url     : https://prove2.me/submissions/1eb3702c-0e26-4e51-a8d8-d349a62fb8c4

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_2b.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbPartBaseChange
import Theorems.hex_53.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_torusRing_hom_ext
import Theorems.hex_6e.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_hT_toZTorus
import Theorems.hex_1f.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_AbPartBC_splitTorus_left_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC
open ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
variable {L L' : Type} [Field L] [Field L']
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC
theorem _root_.solution {X : Type} [AddCommGroup X] (e : L →+* L') {A : Type} [CommRing A] (a : Sp A ⟶ Sp L')
    (t' : Over.mk a ⟶ splitTorus (Sp L') X) (t : Over.mk (a ≫ spMap e) ⟶ splitTorus (Sp L) X)
    (h : ∀ χ, charVal t χ = charVal t' χ) : t'.left ≫ hT (spMap e) X = t.left := by
  have key : (t'.left ≫ toZTorus (Sp L') X : Sp A ⟶ _) = (t.left ≫ toZTorus (Sp L) X : Sp A ⟶ _) := by
    have p : Spec.preimage (t'.left ≫ toZTorus (Sp L') X : Sp A ⟶ _) =
        Spec.preimage (t.left ≫ toZTorus (Sp L) X : Sp A ⟶ _) :=
      torusRing_hom_ext _ _ fun χ => (h χ).symm
    have := congrArg Spec.map p
    rwa [Spec.map_preimage, Spec.map_preimage] at this
  refine splitTorus_left_ext ?_ ?_
  · rw [Category.assoc, hT_toZTorus]; exact key
  · rw [Category.assoc, hT_snd, ← Category.assoc, Over.w t', Over.w t]; rfl
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC
