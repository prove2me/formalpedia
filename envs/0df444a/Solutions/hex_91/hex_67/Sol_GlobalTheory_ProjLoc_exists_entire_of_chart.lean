-- Prove2me | solution 1 for GlobalTheory.ProjLoc.exists_entire_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:40.206926+00:00
-- url     : https://prove2.me/submissions/cfeb4039-47c1-4895-a61e-5d7a599bcd1e

import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeAppLEChartIff
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_b3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatio
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_CxPts_ev_add
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_84.hex_a9.Thm_GlobalTheory_ZJ_mem_range_appLE_chart_iff
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_cohOn_app_surjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points GlobalTheory.CxPts
open scoped LinearAlgebra.Projectivization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjLoc
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} {N : ℕ}
namespace GlobalTheory.ProjLoc
theorem _root_.solution (i : X ⟶ PSpace k N) [IsClosedImmersion i]
    (hp : i ≫ PSpace.str k N = p) (a : Fin (N + 1)) (u : Γ(X, i ⁻¹ᵁ ProjSpace.chart k N a)) :
    ∃ Φ : (Fin (N + 1) → ℂ) → ℂ, Differentiable ℂ Φ ∧ ∀ y ∈ ptsIn p σ (i ⁻¹ᵁ ProjSpace.chart k N a),
      ev p σ _ u y = Φ (fun j => ev p σ _ (ProjSpace.pullRatio i _ a le_rfl j) y) := by
  have hu : u ∈ Set.range (i.appLE (ProjSpace.chart k N a) (i ⁻¹ᵁ ProjSpace.chart k N a) le_rfl).hom := by
    obtain ⟨v, hv⟩ := i.app_surjective _ (ProjSpace.isAffineOpen_chart k N a) u
    exact ⟨v, by rw [Scheme.Hom.appLE_eq_app]; exact hv⟩
  rw [ZJ.mem_range_appLE_chart_iff] at hu
  induction hu using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨fun _ => valR (spMap σ) ⊤ r, differentiable_const _, fun y hy => ?_⟩
      refine (valR_appLE y.1 (i ≫ PSpace.str k N) le_top hy r).trans ?_
      rw [hp, y.2]
    · exact ⟨fun w => w j, differentiable_apply j, fun y _ => rfl⟩
  | zero => exact ⟨fun _ => 0, differentiable_const _, fun y hy => by rw [ev_eq hy, map_zero]⟩
  | one => exact ⟨fun _ => 1, differentiable_const _, fun y hy => by rw [ev_eq hy, map_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨Φ, hΦ, e⟩ := hx
    obtain ⟨Ψ, hΨ, e'⟩ := hy
    exact ⟨fun w => Φ w + Ψ w, hΦ.add hΨ, fun z hz => by rw [ev_add, e z hz, e' z hz]⟩
  | neg x _ hx =>
    obtain ⟨Φ, hΦ, e⟩ := hx
    exact ⟨fun w => -Φ w, hΦ.neg, fun z hz => by rw [ev_eq hz, map_neg, ← ev_eq hz, e z hz]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Φ, hΦ, e⟩ := hx
    obtain ⟨Ψ, hΨ, e'⟩ := hy
    exact ⟨fun w => Φ w * Ψ w, hΦ.mul hΨ, fun z hz => by rw [ev_mul, e z hz, e' z hz]⟩
end GlobalTheory.ProjLoc
