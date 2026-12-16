-- Prove2me | solution 1 for GlobalTheory.UMin.ChartDiv.chart_ratio_mem_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:58:10.153403+00:00
-- url     : https://prove2.me/submissions/4950454a-b0ff-46eb-bdce-3a044296f8ea

import Mathlib
import Definitions.hex_ad.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSecZero
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousCoordsInStandardChartRatio
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartCoordinateRatioMemModelRing
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_05.hex_dc.Thm_GlobalTheory_UMin_CrdChart_pCrd_chart
import Theorems.hex_17.hex_68.Thm_GlobalTheory_ZH_EvCrd_valR_comp
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open GlobalTheory.ProjSpace GlobalTheory.UMin.ThBdl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.ChartDiv
namespace GlobalTheory.UMin.ChartDiv
theorem _root_.solution : ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (M : RatModel k Ω) (n : ℕ) (c : Fin (n + 1) → Ω) (h : M.Z ⟶ PSpace k n) (a : Fin (n + 1)) (z : M.Z), PCrd (M.pt ≫ h) c → z ∈ h ⁻¹ᵁ chart k n a → c a ≠ 0 ∧ ∀ z' ∈ h ⁻¹ᵁ chart k n a, ∀ b, c b / c a ∈ M.O z' := by
  intro k Ω _ _ _ M n c h a z hc hz
  have hx : ⊤ ≤ (M.pt ≫ h) ⁻¹ᵁ chart k n a := M.top_le_preimage_pt (U := h ⁻¹ᵁ chart k n a) ⟨z, hz⟩
  obtain ⟨ha, hb⟩ := GlobalTheory.UMin.CrdChart.pCrd_chart k Ω n (M.pt ≫ h) c a hc hx
  refine ⟨ha, fun z' hz' b => ?_⟩
  rw [← hb b, Points.valR_comp, ← Points.valF_eq_valR]
  exact RatModel.valF_mem_O hz' _
end GlobalTheory.UMin.ChartDiv
