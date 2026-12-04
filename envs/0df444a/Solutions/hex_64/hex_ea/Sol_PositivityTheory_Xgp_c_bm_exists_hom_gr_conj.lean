-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.gr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:56.426163+00:00
-- url     : https://prove2.me/submissions/05d77c6b-b6ad-48db-ab93-76fccd89799a

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
import Definitions.hex_ca.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixConjugationStatement
import Definitions.hex_e8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentreStatement
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_RefNorm
import Definitions.hex_6c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBlockpos
import Definitions.hex_dc.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsGram
import Definitions.hex_b0.hex_ba.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsHom
import Theorems.hex_89.hex_7e.Thm_PositivityTheory_Xgp_c_bm_exists_hom_blockG_conj
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_15.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_ptIdeal_centre
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_19.hex_30.Thm_GlobalTheory_T_conjugate_point_same_centre
import Theorems.hex_ed.hex_dd.Thm_GlobalTheory_T_gramAt_conj_point_map_conj
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x}
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution (tie : FlagTie M 𝔐) (F τ w G) (h : Gr tie F τ w G) :
    Gr tie F τ (conjVec w) (G.map (starRingEnd ℂ)) := by
  obtain ⟨hF, gd, z, Γ, hw, hi, hΓ, hp, rfl⟩ := h
  have hcc := GlobalTheory.T.conjugate_point_same_centre 𝔐.X M.Ω 𝔐.ξ _ _ M.x z w
  refine ⟨hF, ?_, _, _, hcc.2 hw, ?_, GlobalTheory.T.gramAt_conj_point_map_conj E H D l Xo c Y S M.Ω _ _ M.x 𝔐 z _ _ _ hΓ, ?_,
    (blockG_conj Γ).symm⟩
  · have e : mCoordIdeal (conjVec w) = mCoordIdeal w :=
      (ptIdeal_centre (hcc.2 hw) (𝔐.all _)).symm.trans
        ((congrArg (ptIdeal 𝔐.ξ M.x) (Subtype.ext hcc.1)).trans (ptIdeal_centre hw (𝔐.all _)))
    rwa [e]
  · show centre _ ∈ _
    rw [hcc.1]
    exact hi
  · show (Γᴴᵀ).PosDef
    rw [hp.1.eq]
    exact hp.transpose
end PositivityTheory.Xgp.c_bm_exists_hom
