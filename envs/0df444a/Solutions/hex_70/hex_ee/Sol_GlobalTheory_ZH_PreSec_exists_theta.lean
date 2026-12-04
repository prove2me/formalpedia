-- Prove2me | solution 1 for GlobalTheory.ZH.PreSec.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:02.432061+00:00
-- url     : https://prove2.me/submissions/244a2dde-e8c9-44c9-90cd-bb231a11452a

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a6.hex_ed.Thm_GlobalTheory_SepPoints_exists_sec_meetsFibres
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_geometricallyIntegral_of_smooth
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreSec
open GlobalTheory.Points GlobalTheory.ExpansionLinear
namespace GlobalTheory.ZH.PreSec
theorem _root_.solution (hS : SecBaseChangeSt) {S X : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) (p : X ⟶ S)
    (ψ : X ⟶ P.A.left) [IsIso ψ] (hψ : ψ ≫ P.A.hom = p) (L : LB X) (hL : L.IsLB) (H : LBIso L (P.L.pull ψ)) (z : S) :
    ∃ (N : S.Opens) (σ : LB.Sec (L.pull (p ⁻¹ᵁ N).ι)), z ∈ N ∧
      ∀ z' ∈ N, ∃ x ∈ nonzeroLocus σ, p ((p ⁻¹ᵁ N).ι x) = z' := by
  have := P.isAb.smooth
  have := P.isAb.geomConnected
  have : GeometricallyIntegral P.A.hom := geometricallyIntegral_of_smooth _
  obtain ⟨V, hV, θ, hθ⟩ := SepPoints.exists_sec_meetsFibres hS P z
  subst hψ
  let i := ((ψ ≫ P.A.hom) ⁻¹ᵁ V).ι
  have sq : IsPullback (i ≫ ψ) ((ψ ≫ P.A.hom) ∣_ V) P.A.hom (V.ι ≫ 𝟙 S) :=
    (isPullback_morphismRestrict (ψ ≫ P.A.hom) V).flip.paste_horiz (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩ :
      IsPullback ψ (ψ ≫ P.A.hom) P.A.hom (𝟙 S))
  let k : _ ⟶ (overRes (T := baseOver S) V ⊗ P.A).left := sq.flip.isoPullback.hom
  have k₁ : k ≫ (fst (overRes (T := baseOver S) V) P.A).left = (ψ ≫ P.A.hom) ∣_ V := sq.flip.isoPullback_hom_fst
  have k₂ : k ≫ (snd (overRes (T := baseOver S) V) P.A).left = i ≫ ψ := sq.flip.isoPullback_hom_snd
  have hk : Function.Surjective k := sq.flip.isoPullback.hom.homeomorph.surjective
  obtain ⟨σ, hσ⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (LB.isLB_pull hL i) (LB.isLB_pull P.isLB (i ≫ ψ))
    (LBIso.chartPull (chartPullPull L i) (chartPullSame P.L _ _ _ i fun _ => rfl) H)
    (chartSec (chartPullOne P.L _ k _ k₂.symm) θ)
  rw [nonzeroLocus_chartSec _ _ fun y _ _ => exists_chart (LB.isLB_pull P.isLB (i ≫ ψ)) y] at hσ
  refine ⟨V, σ, hV, fun z' hz' => ?_⟩
  obtain ⟨x, hx, e⟩ := hθ ⟨z', hz'⟩
  obtain ⟨y, rfl⟩ := hk x
  refine ⟨y, hσ.ge hx, ?_⟩
  have e₁ : ((ψ ≫ P.A.hom) ∣_ V) y = ⟨z', hz'⟩ := (congrArg (fun q => q y) k₁).symm.trans e
  exact (congrArg (fun q => q y) (morphismRestrict_ι (ψ ≫ P.A.hom) V)).symm.trans (congrArg V.ι e₁)
end GlobalTheory.ZH.PreSec
