-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_local.exists_frameDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:41.474155+00:00
-- url     : https://prove2.me/submissions/d536d517-8d24-489e-84d9-84a546999a7b

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Theorems.hex_af.hex_6a.Thm_PositivityTheory_Xgp_c_bm_exists_local_inBlockChart_of_inChart
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_15.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_exists_ptIdeal_eq
import Theorems.hex_a6.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_PB_form_mem_mCoordIdeal_iff
import Theorems.hex_59.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_inBlockChart_centre_iff
import Theorems.hex_15.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_ptIdeal_centre
import Theorems.hex_f0.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_PB_unitAt_iff_of_valAt
import Theorems.hex_28.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_valAt_form
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_T_valAt_iff_value_at
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Q₀ : Ideal (MRing J)}
namespace PositivityTheory.Xgp.c_bm_exists_local
theorem _root_.solution {Z : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ Z}
    {x : (Σ k, J k) → Ω} (tie : CoordTie ℤ ξ fun c' : (k : K) → J k => ∏ k, x ⟨k, c' k⟩)
    {z : Spec (CommRingCat.of ℂ) ⟶ Z} {w : (Σ k, J k) → ℂ} (hz : genPt ξ ⤳ centre z) (hw : CoordsAt ξ x z w)
    {c : ∀ k, J k} (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) {G : Ideal (MRing J) → Prop} (hG : HoldsOff (mCoordIdeal w) G) :
    ∃ f : Ω, InFrameDomain x c f w ∧
      ∀ p : Cpt ξ, InChart ξ (segreCoord x) c p → unitAt ξ p f → InBlockChart ξ x c p ∧ G (ptIdeal ξ x p) := by
  obtain ⟨d, h, hd, h0, hG⟩ := hG
  refine ⟨MvPolynomial.aeval x h / ∏ k, x ⟨k, c k⟩ ^ d k, ⟨hc, _,
    (GlobalTheory.T.valAt_iff_value_at Z Ω ξ K J x tie z w hz hw _ _).1 (valAt_form hw hz hc hd), ?_⟩, fun p hp hu => ?_⟩
  · rw [form_mem_mCoordIdeal_iff w hd] at h0
    exact div_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k))
  · have hb := inBlockChart_of_inChart hp
    refine ⟨hb, hG _ ?_⟩
    obtain ⟨R, _, z', w', e, hw', -⟩ := exists_ptIdeal_eq tie p
    have hz' : genPt ξ ⤳ centre z' := e ▸ p.2
    obtain rfl : p = ⟨centre z', hz'⟩ := Subtype.ext e.symm
    have hc' := (inBlockChart_centre_iff hw' hz' c).1 hb
    rw [ptIdeal_centre hw' hz', form_mem_mCoordIdeal_iff w' hd]
    rw [unitAt_iff_of_valAt (valAt_form hw' hz' hc' hd) hz'] at hu
    intro h1
    exact hu (by rw [h1, zero_div])
end PositivityTheory.Xgp.c_bm_exists_local
