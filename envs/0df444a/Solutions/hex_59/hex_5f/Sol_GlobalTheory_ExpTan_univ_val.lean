-- Prove2me | solution 1 for GlobalTheory.ExpTan.univ_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:22.333049+00:00
-- url     : https://prove2.me/submissions/0476dcf3-b655-4f9a-8977-2ce71caa6e41

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Theorems.hex_09.hex_d9.Thm_GlobalTheory_ExpTan_le_wchart_iff
import Theorems.hex_f1.hex_3a.Thm_GlobalTheory_ExpTan_valR_of_corr
import Theorems.hex_2c.hex_47.Thm_P2M_GlobalTheory_ConstTanRed_comp_gt_T_cc023716ebeb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T : Over (Sp R)}
variable {H : Over (Sp R)} [GrpObj H] {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T}
namespace GlobalTheory.ExpTan
theorem _root_.solution (hΦ : Represents Φ) {A : Type} [CommRing A] {s : Sp A ⟶ Sp R} (x : Over.mk s ⟶ H) :
    (Φ _ x).b.left = x.left ≫ (Φ H (𝟙 H)).b.left ∧ ∀ χ j,
      (⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D _ (Φ _ x).b χ) j ↔
        ⊤ ≤ x.left ⁻¹ᵁ LB.wchart D.P.L (DegPre.gtφT D H (Φ H (𝟙 H)).b χ) j) ∧
      valR (A := A) (𝟙 _) (LB.wchart D.P.L (DegPre.gtφT D _ (Φ _ x).b χ) j) (((Φ _ x).s χ).s j).val =
        valR (A := A) x.left (LB.wchart D.P.L (DegPre.gtφT D H (Φ H (𝟙 H)).b χ) j) (((Φ H (𝟙 H)).s χ).s j).val := by
  have h := hΦ.1 _ _ x (𝟙 H)
  rw [Category.comp_id] at h
  refine ⟨h.1, fun χ j => ?_⟩
  have hφ : DegPre.gtφT D _ (Φ _ x).b χ = fun k => x.left ≫ DegPre.gtφT D H (Φ H (𝟙 H)).b χ k :=
    funext fun k => (ConstTanRed.comp_gtφT D x _ _ (Over.OverMorphism.ext h.1.symm) χ k).symm
  exact ⟨by rw [hφ]; exact le_wchart_iff _ _ _ _,
    valR_of_corr (A := A) D.P.isLB ((Φ _ x).isGen χ) ((Φ H (𝟙 H)).isGen χ) x.left hφ (h.2 χ) j⟩
end GlobalTheory.ExpTan
