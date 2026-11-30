-- Prove2me | solution 1 for CoverDenseAlt.Met.vl_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:28:43.878885+00:00
-- url     : https://prove2.me/submissions/eb23558c-1474-4d1a-8f89-3bd2aa28848c

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_55.hex_58.Thm_CoverDenseAlt_Met_evp_cont
import Theorems.hex_c1.hex_65.Thm_CoverDenseAlt_Met_val_evp
import Theorems.hex_be.hex_81.Thm_CoverDenseAlt_Met_unitAt_iff
import Theorems.hex_ba.hex_ee.Thm_CoverDenseAlt_Met_exists_poly
import Theorems.hex_b2.hex_92.Thm_CoverDenseAlt_Met_vl_eq
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_7c.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_in_chart
import Theorems.hex_77.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_spec
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_10.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_den
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {y : (Σ k, J k) → Ω}
namespace CoverDenseAlt.Met
theorem _root_.solution (hall : ∀ q : X, genPt ξ ⤳ q)
    (tie : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) {z₀ : Sp ℂ ⟶ X} {w₀ : (Σ k, J k) → ℂ}
    (h : CoordsAt ξ y z₀ w₀) {a : Ω} {s₀ : ℂ} (hs : ValAt ξ z₀ a s₀) :
    ContinuousWithinAt (vl ξ y a) {w | ∃ z : Sp ℂ ⟶ X, CoordsAt ξ y z w} w₀ := by
  choose c hc using h.1
  replace hc : ∀ k, w₀ ⟨k, c k⟩ ≠ 0 := fun k => (hc k).ne_zero
  obtain ⟨s, hs1, hs2, hs3⟩ := TieFrame.exists_den tie (ArchB.in_chart (hall _) h hc) (ArchB.val_spec hs).2
  obtain ⟨P₂, hP₂⟩ := exists_poly hs1
  obtain ⟨P₁, hP₁⟩ := exists_poly hs3
  have h2 : evp c P₂ w₀ ≠ 0 := by
    have := val_evp (hall _) h c hc P₂
    rw [hP₂] at this
    exact (unitAt_iff tie.gen _ this).1 hs2
  have key : ∀ (w : (Σ k, J k) → ℂ), (∀ k, w ⟨k, c k⟩ ≠ 0) → evp c P₂ w ≠ 0 →
      (∃ z : Sp ℂ ⟶ X, CoordsAt ξ y z w) → vl ξ y a w = evp c P₁ w * (evp c P₂ w)⁻¹ := by
    rintro w hw hw2 ⟨z, hz⟩
    have v1 := val_evp (hall _) hz c hw P₁
    have v2 := val_evp (hall _) hz c hw P₂
    rw [hP₁] at v1
    rw [hP₂] at v2
    have v3 := CxVal.mul v1 (CxVal.inv v2 hw2)
    rw [mul_comm s a, mul_inv_cancel_right₀ hs2.1] at v3
    exact vl_eq hall tie hz v3
  have e1 : ∀ᶠ v : (Σ k, J k) → ℂ in 𝓝 w₀, ∀ k, v ⟨k, c k⟩ ≠ 0 :=
    eventually_all.2 fun k => (continuous_apply _).continuousAt.eventually_ne (hc k)
  have e2 := (evp_cont c P₂ hc).eventually_ne h2
  refine ((evp_cont c P₁ hc).mul ((evp_cont c P₂ hc).inv₀ h2)).continuousWithinAt.congr_of_eventuallyEq ?_
    (key w₀ hc h2 ⟨z₀, h⟩)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with w h1 h2 h3
  exact key w h1 h2 h3
end CoverDenseAlt.Met
