-- Prove2me | solution 1 for GlobalTheory.UU.Eqv.isAdd_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:48:24.92726+00:00
-- url     : https://prove2.me/submissions/95b520ed-19cf-451d-8800-5c4caae8f09c

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RedIffReduction
import Definitions.hex_58.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsZeroOfRed
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansionsStatement
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaAction
import Theorems.hex_6b.hex_b0.Thm_GlobalTheory_UU_Eqv_pull_b
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_UU_Eqv_pull_val
import Theorems.hex_73.hex_da.Thm_GlobalTheory_UU_Eqv_val_cubAtT
import Theorems.hex_18.hex_27.Thm_GlobalTheory_TauPull_corr_of_dense
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Eqv
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {T : Over (Spec (CommRingCat.of R))} {φ : TF (R := R) F ⟶ T}
namespace GlobalTheory.UU.Eqv
theorem _root_.solution [IsReduced T.left] (hd : ∀ z (U : T.left.Opens), (U : Set T.left).Nonempty → φ.left z ∈ U)
    {g₁ g₂ g₃ : GtPt D T} {h₁ h₂ h₃ : GtPtF D F} (p₁ : GtPt.IsPullF F φ.left g₁ h₁) (p₂ : GtPt.IsPullF F φ.left g₂ h₂)
    (p₃ : GtPt.IsPullF F φ.left g₃ h₃) (H : h₁.IsAdd h₂ h₃) : g₁.IsAdd g₂ g₃ := by
  have : IsProper D.P.A.hom := D.P.isAb.proper
  have : D.P.A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from D.P.A.hom]; infer_instance
  obtain ⟨z⟩ : Nonempty (TF (R := R) F).left := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F)⟩
  have dom : IsDominant φ.left := ⟨dense_iff_inter_open.2 fun U hU hne => ⟨φ.left z, hd z ⟨U, hU⟩ hne, z, rfl⟩⟩
  obtain ⟨hb, hv⟩ := (isAdd_iff _ _ _).1 H
  refine ⟨Over.OverMorphism.ext (ext_of_isDominant φ.left ?_), fun χ =>
    GlobalTheory.TauPull.corr_of_dense D.P.isLB φ.left z (hd z) fun J hJ => ?_⟩
  · rw [pull_b p₁, pull_b p₂, pull_b p₃, ← MonObj.comp_mul] at hb
    exact congrArg (fun q => q.left) hb
  · have e := hv χ z J hJ
    rw [pull_val p₁ χ hJ, pull_val p₂ χ hJ, pull_val p₃ χ hJ, pull_b p₁, pull_b p₂] at e
    exact (val_mul hJ _ _ _).trans ((congrArg₂ (· * ·) rfl (val_cubAtT hJ χ _ _)).trans
      (e.trans (val_mul hJ _ _ _).symm))
end GlobalTheory.UU.Eqv
