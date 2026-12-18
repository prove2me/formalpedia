-- Prove2me | solution 1 for GlobalTheory.T.chart_smooth_relative_dimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:51:37.546792+00:00
-- url     : https://prove2.me/submissions/ec95c2b9-75a9-4d6d-9cb3-498ec0aca395

import Mathlib
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimension
import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_78.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimensionStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_12.hex_12.Thm_GlobalTheory_LocM_FullFlagDim_smoothOfRelativeDimension_lift
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (Z : Mdl Y i₀), (∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) → ∀ (a : Fin Z.m) (g : Sp Γ(Z.X, (Z.U a).1) ⟶ (Xo Z.i.l).XF Z.i.c), g ≫ (Y Z.i).j = Z.chart a ≫ Z.π → SmoothOfRelativeDimension (∑ τ : E →+* ℂ, (Dw.mult τ).choose 2) g := by
  first | exact @GlobalTheory.LocM.FullFlagDim.smoothOfRelativeDimension_lift | exact GlobalTheory.LocM.FullFlagDim.smoothOfRelativeDimension_lift | (intros; apply GlobalTheory.LocM.FullFlagDim.smoothOfRelativeDimension_lift <;> assumption)
end _root_.GlobalTheory.T
