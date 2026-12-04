-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HolChart.smoothDim_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:42.086686+00:00
-- url     : https://prove2.me/submissions/bdb35c33-efaf-4d3e-bc03-34d80be222b2

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
import Theorems.hex_d6.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HolChart_card_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_9f.hex_75.Thm_GlobalTheory_IsAffineQuotient_isOpenMap
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_KeyPow_exists_isLieBasis
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_f3.Thm_GlobalTheory_ResultantNorm_card_eq
import Theorems.hex_df.hex_d0.Thm_GlobalTheory_Retract_connectedSpace
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_base
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
open GlobalTheory.CompanionTheory.Ar.Flat.HolChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HolChart
theorem _root_.solution {R : Type} [CommRing R] (t : SAB H (Sp R)) (n : ℕ)
    (hb : ∀ (κ : Type) [Field κ] (f : R →+* κ) (t₀ : SAB H (Sp κ)), SABMap t₀ t (spMap f) →
      ∃ v : Fin n → (epsR κ ⟶ t₀.G), IsLieBasis v) :
    SmoothOfRelativeDimension n t.G.hom := by
  classical
  have := t.semi.smooth
  have key : ∀ x : t.G.left, ∃ W : t.G.left.Opens, x ∈ W ∧ SmoothOfRelativeDimension n (W.ι ≫ t.G.hom) := by
    intro x
    obtain ⟨d, W, hx, hd⟩ := H1.exists_dim t.G.hom x
    let p : PrimeSpectrum R := t.G.hom x
    let f : R →+* p.asIdeal.ResidueField := algebraMap R _
    obtain ⟨t₀, ⟨m⟩⟩ := exists_sab (spMap f) t
    have := t₀.semi.smooth
    have := t₀.semi.geomConnected
    have : ConnectedSpace t₀.G.left := GeometricallyConnected.connectedSpace t₀.G.hom t₀.G.hom.isOpenMap
    obtain ⟨e, he⟩ := exists_dim_of_preconnected t₀.G.hom (Classical.arbitrary _)
    obtain ⟨v, hv⟩ := hb _ f t₀ m
    obtain ⟨w, hw⟩ := GlobalTheory.KeyPow.exists_isLieBasis t₀.G he
    have hne : n = e := card_eq v hv w hw
    have hpt : t.G.hom x = spMap f (default : PrimeSpectrum p.asIdeal.ResidueField) := by
      apply PrimeSpectrum.ext
      change p.asIdeal = Ideal.comap f _
      rw [show (default : PrimeSpectrum p.asIdeal.ResidueField).asIdeal = ⊥ from Ideal.eq_bot_of_prime _]
      exact (Ideal.ker_algebraMap_residueField p.asIdeal).symm
    obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback x _ hpt
    have hax : m.cm.F (m.cart.1.isoPullback.inv z) = x := by
      rw [← Scheme.Hom.comp_apply, m.cart.1.isoPullback_inv_fst, hz₁]
    have hdn := H1.dim_base m.cart.1 hd he (m.cart.1.isoPullback.inv z) (by rw [hax]; exact hx)
    exact ⟨W, hx, by rw [hne, ← hdn]; exact hd⟩
  choose W hW hd using key
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) := HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension n) W
    (top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩) hd
end GlobalTheory.CompanionTheory.Ar.Flat.HolChart
