-- Prove2me | solution 2 for SheetDecomposition.goodExp_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:01:17.950319+00:00
-- url     : https://prove2.me/submissions/19af134e-ed99-463d-8f28-19f049864d77

import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpen
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_de.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FibreAtPeriod_fibreLatVec_of_period
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_SmoothLocusAdd_IsSumAt_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_c6.hex_28.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_vertical
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv
namespace SheetDecomposition
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
    {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n)
    (R : RiemLat E g (FU.Di i).La) (P : (FU.Di i).La →+ (Fin g → ℂ)) (h : Matrix (Fin g) (Fin g) ℂ)
    (hP : IsPeriod (FU.Di i) ty P) (hR : R.form = (FU.Di i).EF) (hd : IsUnit h.det) (hPh : ∀ x, P x = h *ᵥ R.P x)
    (hol : IsHolTo Set.univ fun ζ => (FU.ex i P ζ).left) :
    GoodExp Xo.univ.t (FU.u i P) R (fun x => h *ᵥ x) fun ζ => (FU.ex i P ζ).left := by
  have hv : ∀ ζ, (FU.ex i P ζ).left ≫ Xo.univ.t.G.hom = FU.u i P := fun ζ => Over.w _
  refine ⟨hol, hv, ?_, fun w₁ w₂ u h₁ h₂ => ?_, fun u hu h0 => ?_, fun A₀ x v hx => ?_⟩
  · exact congrArg (fun a => a.left) ((FU.ex_ker i P hP 0).2 (zero_mem _))
  · exact ((FU.ex_diff i P hP).2 (Over.homMk u (isDerivAt0_vertical _ _ hv h₁)) h₁.1).unique h₁ h₂
  · exact ((FU.ex_diff i P hP).2 (Over.homMk u hu) h0).exists
  · exact FibreAtPeriod.fibreLatVec_of_period E H D l Xo σ g ty FU i R P h hP hR hd hPh A₀ x v hx
end SheetDecomposition
