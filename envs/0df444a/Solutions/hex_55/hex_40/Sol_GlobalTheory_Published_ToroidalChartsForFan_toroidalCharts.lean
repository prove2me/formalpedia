-- Prove2me | solution 1 for GlobalTheory.Published.ToroidalChartsForFan.toroidalCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:31:58.307483+00:00
-- url     : https://prove2.me/submissions/b6746f78-6889-4cb4-be0d-766702748662

import Mathlib
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Theorems.hex_31.hex_03.Thm_GlobalTheory_MumfordChart_HasChartOf_hasChart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.ToroidalChartsForFan
namespace GlobalTheory.Published.ToroidalChartsForFan
theorem _root_.solution (h : ToroidalChartsForFan)
    (hφ : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ),
      ∃ φ : InvFun (𝓞 E), IsPolFan H.bar q φ ∧ NoSelfInt H.bar q φ) : ToroidalCharts := by
  intro E _ _ _ H Dw hr l Xo c
  obtain ⟨φ, h₁, h₂⟩ := hφ E H (min Dw.p Dw.q)
  obtain ⟨Y, BD, d, k, -, -, h₃, h₄, -, h₅, -⟩ := h E H Dw hr φ h₁ h₂ l Xo c
  exact ⟨Y, h₃, h₄, fun x hx => (h₅ x hx).hasChart⟩
end GlobalTheory.Published.ToroidalChartsForFan
