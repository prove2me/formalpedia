-- Prove2me | solution 1 for PositivityTheory.Xgp.t_c_bm_exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:11.40816+00:00
-- url     : https://prove2.me/submissions/cc5d51b4-8f0b-4522-936a-6ddcd5da9001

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
import Theorems.hex_df.hex_c3.Thm_PositivityTheory_Xgp_c_bm_exists_hom_gr_good
import Theorems.hex_ad.hex_c0.Thm_PositivityTheory_Xgp_c_bm_exists_hom_gr_tor
import Theorems.hex_64.hex_ea.Thm_PositivityTheory_Xgp_c_bm_exists_hom_gr_conj
import Theorems.hex_d8.hex_7b.Thm_PositivityTheory_Xgp_c_bm_exists_hom_gr_comp
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_96.hex_21.Thm_GlobalTheory_KeyFam_SamePeriod_exists_hom
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_71.hex_10.Thm_PositivityTheory_Xgp_c_bm_exists_hom_exists_hom
import Theorems.hex_c2.hex_41.Thm_PositivityTheory_Xgp_t_c_bm_exists_gram
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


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
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (M : FlagModel y (CMType H) (D.p + D.q) D.p) (𝔐 : HodgeCpt Y S M.x) (tie : FlagTie M 𝔐), ∀ (n : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (s : Rb.X → Rb.X → ℂ), (∀ (x : Rb.X) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X), CoordsAt 𝔐.ξ M.x z (Rb.lift x x) → (x ∉ bdry s ↔ 𝔐.Interior z)) → ∀ (q : ℕ) (O : Fin q → Set Rb.X) (F : Fin q → FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk), (∀ x, ∃ l, x ∈ O l) → (∀ l, M.IsFrame (F l)) → (∀ l, ∀ x ∈ O l, M.GoodAt (F l) (mCoordIdeal (Rb.lift x x))) → ∃ hom : CMType H × Fin (D.p + D.q) → HermLine ι, (∀ p, (hom p).a = M.dy p) ∧ (∀ l, ∀ x ∈ O l \ bdry s, ∀ p, M.IsInducedAt (F l) (Rb.lift x x) p (blockG (baseGram tie (F l) p.1 Rb x)) (hom p)) ∧ ∀ p, ∀ z ∈ mcPts (mCoordIdeal y), ∀ x, x ∉ bdry s → SameOrbit (basePart M.blk z) (Rb.lift x x) → (hom p).h (fun q => starRingEnd ℂ (z q)) = (hom p).h z := by
  intro E _ _ _ H D Xo l c Y S K _ ι _ Φ _ y M 𝔐 tie n Rb s hInt q O F _ hF hgd
  choose hom h1 h2 h3 using PositivityTheory.Xgp.c_bm_exists_hom.exists_hom (PositivityTheory.Xgp.c_bm_exists_hom.gr_good tie)
    (PositivityTheory.Xgp.c_bm_exists_hom.gr_tor tie) (PositivityTheory.Xgp.c_bm_exists_hom.gr_conj tie)
    (PositivityTheory.Xgp.c_bm_exists_hom.gr_comp tie)
  refine ⟨hom, h1, fun i x hx p => h2 p _ _ _ ?_, fun p z _ _ _ _ => h3 p z⟩
  obtain ⟨z, -, hz⟩ := (GlobalTheory.T.complex_points_iff_centres 𝔐.X M.Ω 𝔐.ξ _ _ M.x 𝔐.tie _).1 (Rb.mem x x (Rb.mem_U x))
  have hi := (hInt x z hz).1 hx.2
  obtain ⟨g1, g2, -⟩ := PositivityTheory.Xgp.t_c_bm_exists_gram E H D Xo l c Y S K ι Φ y M 𝔐 tie (F i) (hF i) p.1 _ z hz hi
    (hgd i x hx.1)
  exact ⟨hF i, hgd i x hx.1, z, _, hz, hi, g1, g2, rfl⟩
end PositivityTheory.Xgp
