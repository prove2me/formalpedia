-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_P_Ch_germ_eval_51c5be844a79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:20.321644+00:00
-- url     : https://prove2.me/submissions/1fac62ea-bf1a-4c9c-9327-4ad126cf822a

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_6c.hex_b2.Thm_P2M_ChowFormHeightComparison__CF_P_germ_algX_175cc67bda7c
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_7e.hex_86.Thm_P2M_ChowFormHeightComparison__CF_A_eval_Hom_mul_9d11b76c6a48
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
namespace ChowFormHeightComparison₂.CF.P
namespace Ch
theorem _root_.solution (h : Ch p s k t) {z : Z} (hz : z ∈ nonzeroLocus (s k)) {i : B.ι} (hi : z ∈ B.U i) {d : ℕ}
    {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) :
    (Z.presheaf.germ _ z hi).hom (eval₂Hom (algX p (B.U i)) (fun j => (s j).f i) g) =
      (Z.presheaf.germ _ z hz).hom (eval₂Hom (algX p _) t g) * (Z.presheaf.germ _ z hi).hom ((s k).f i) ^ d := by
  rw [coe_eval₂Hom, coe_eval₂Hom, hom_eval₂, hom_eval₂]
  have hc : (Z.presheaf.germ _ z hi).hom.comp (algX p (B.U i)) =
      (Z.presheaf.germ _ z hz).hom.comp (algX p (nonzeroLocus (s k))) := by
    ext r
    exact germ_algX hi hz r
  have hfun : (fun j => (Z.presheaf.germ _ z hi).hom ((s j).f i)) =
      fun j => (Z.presheaf.germ _ z hz).hom (t j) * (Z.presheaf.germ _ z hi).hom ((s k).f i) :=
    funext fun j => h.germ hz hi j
  rw [hfun, hc]
  have := eval₂Hom_mul ((Z.presheaf.germ _ z hz).hom.comp (algX p (nonzeroLocus (s k))))
    (fun j => (Z.presheaf.germ _ z hz).hom (t j)) hg ((Z.presheaf.germ _ z hi).hom ((s k).f i))
  rw [coe_eval₂Hom, coe_eval₂Hom] at this
  exact this
end Ch
end ChowFormHeightComparison₂.CF.P
