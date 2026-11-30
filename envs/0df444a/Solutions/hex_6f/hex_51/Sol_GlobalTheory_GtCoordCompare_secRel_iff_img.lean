-- Prove2me | solution 1 for GlobalTheory.GtCoordCompare.secRel_iff_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:34:19.413813+00:00
-- url     : https://prove2.me/submissions/d6c06e39-ab7c-45c4-8ee6-d27cf74035bd

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_CanonicalRigidImages
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosets
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatSurjectiveKernel
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_GtCoordCompare_sval_mul_val
import Theorems.hex_5a.hex_1b.Thm_GlobalTheory_GtCoordCompare_gs_toTop
import Theorems.hex_34.hex_b9.Thm_P2M_GlobalTheory_GtCoordCompare_comp___d03752202b0c
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CanonicalRigidImages
open GlobalTheory GlobalTheory.GtCoordCompare
variable {Y G B : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] (q : G ⟶ B) {φ : K → (B ⟶ Y)} {φ' : K → (G ⟶ Y)}
  {ε ε' : K → ℤ}
variable {q} {x : LB.Gen (LB.LinComb L φ' ε')} {V : B.Opens}
namespace GlobalTheory.GtCoordCompare
theorem _root_.solution (hL : L.IsLB) (hx : x.IsGen) (hε : ∀ k, ε' k = -ε k) (hφ : ∀ k, φ' k = q ≫ φ k)
    (s : LB.Sec (LB.LinComb L (fun k => V.ι ≫ φ k) ε)) (a : Γ(G, q ⁻¹ᵁ V)) :
    GeneratorPullback.SecRel L _ _ (fnSec L (toTop _ a)) _ _ s (q ∣_ V) _ _ (LB.pullGen L _ _ x (q ⁻¹ᵁ V).ι) ↔ Img q x V s a := by
  have f : ∀ {Z : Scheme.{0}} (l : Z ⟶ (q ⁻¹ᵁ V).toScheme) (z : Z) (J), Good L z J →
      sval (fnSec L (toTop _ a)) l z J = gs (l ≫ (q ⁻¹ᵁ V).ι) z _ a := fun l z J hJ =>
    (gs_res l z le_top (hJ.mem PEmpty.elim l) _).trans (gs_toTop _ l z a)
  have p := isPullback_morphismRestrict q V
  obtain ⟨h₁, h₂⟩ := secRel_iff hL _ _ (fnSec L (toTop _ a)) _ _ s (q ∣_ V) _ _ (LB.pullGen L _ _ x (q ⁻¹ᵁ V).ι)
  refine ⟨fun H Z r g e z j hj => ?_, fun H => h₂ fun y J hJ => ?_⟩
  · obtain ⟨J, hJ⟩ := TorusCoord.exists_good' hL z
    have E := h₁ H Z (p.lift r g e) z J hJ
    rw [f _ z J hJ, val_pull hJ, p.lift_fst, p.lift_snd] at E
    exact E.trans (sval_mul_val s hx hε (comp_φ hφ e) hJ hj)
  · rw [f _ y J hJ, val_pull hJ, Category.id_comp, Category.id_comp]
    exact H _ _ _ p.w y _ (hJ.mem _ _) |>.trans (sval_mul_val s hx hε (comp_φ hφ p.w) hJ (hJ.mem _ _)).symm
end GlobalTheory.GtCoordCompare
