-- Prove2me | solution 1 for CoverDenseAlt.Met.chart_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:10:35.059293+00:00
-- url     : https://prove2.me/submissions/34ebc322-7f96-4b8d-8d68-64cf7dd6628a

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_ba.hex_ee.Thm_CoverDenseAlt_Met_exists_poly
import Theorems.hex_73.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_chart_le_regAt
import Theorems.hex_e9.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_frame_basic
import Theorems.hex_59.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_unitAt_of_sum
import Theorems.hex_fd.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_ideal_eq_top
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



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
theorem _root_.solution {κ : Type} {x : κ → Ω} (tie : CoordTie ℤ ξ x) {E : Type} [AddCommGroup E] [Module Ω E]
    {L : Lat ξ E} (hL : L.IsVB (Module.finrank Ω E) ⊤) (c : κ) :
    ∃ (n : ℕ) (P : Fin n → MvPolynomial κ ℤ) (B : Fin n → Module.Basis (Fin (Module.finrank Ω E)) Ω E),
      (∀ l p, InChart ξ x c p → unitAt ξ p (MvPolynomial.aeval (fun j => x j / x c) (P l)) → L.IsFrameAt (B l) p) ∧
      ∀ p, InChart ξ x c p → ∃ l, unitAt ξ p (MvPolynomial.aeval (fun j => x j / x c) (P l)) := by
  by_cases hc : x c = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun p hp => (hp.1 hc).elim⟩
  let S : Set (chartRing ℤ x c) := {g | ∃ b : Fin (Module.finrank Ω E) → E, Submodule.span Ω (Set.range b) = ⊤ ∧
    ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p g → L.IsFrameAt b p}
  have hS : Ideal.span S = ⊤ := TieFrame.ideal_eq_top tie hc _ fun p hp => by
    obtain ⟨g, hg, b, hu, hb, hb'⟩ := TieFrame.exists_frame_basic tie hL hp
    exact ⟨⟨g, hg⟩, Ideal.subset_span ⟨b, hb, hb'⟩, hu⟩
  have h1 : (1 : chartRing ℤ x c) ∈ Submodule.span (chartRing ℤ x c) S := (Ideal.eq_top_iff_one _).1 hS
  obtain ⟨n, a, g, hag⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hb' using fun l => (g l).2
  choose P hP using fun l => exists_poly (g l).1.2
  refine ⟨n, P, fun l => basisOfTopLeSpanOfCardEqFinrank (b l) (hb l).ge (Fintype.card_fin _), fun l p hp hu => ?_,
    fun p hp => ?_⟩
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    rw [hP] at hu
    exact hb' l p hp hu
  · simp only [hP]
    refine TieFrame.exists_unitAt_of_sum tie.gen p _ (fun l => (a l : Ω))
      (fun l => TieFrame.chart_le_regAt tie hp (g l).1.2) (fun l => TieFrame.chart_le_regAt tie hp (a l).2) ?_
    have := congrArg (chartRing ℤ x c).val hag
    simpa [map_sum] using this
end CoverDenseAlt.Met
