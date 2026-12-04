-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Geo.toExt_mulE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:19.207561+00:00
-- url     : https://prove2.me/submissions/70c7a64e-1340-4e15-96f8-a0b48cf94fe7

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_Vanishing_restr_pullChart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Geo
variable (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HilbertSamuel.Geo
theorem _root_.solution (j : ℕ) (f : H0 G.str (G.adj₂ j) ⊤) :
    G.toExt E j (G.mulE j f) = (G.baseChange E).mulE j (G.toExt₂ E j f) := by
  refine (restr_pullChart (G.chartAdj E j) (G.isPullback_fst E).w (W := ⊤) le_top le_rfl le_top le_top _).symm.trans
    (congrArg _ ?_)
  refine (pullChart_mul _ (quotChart (G.baseChange E).K.isLB (G.baseChange E).isLBA (G.baseChange E).isLB₂
    (G.baseChange E).isLB rfl) (chartPullQuot (GlobalTheory.chartPullPull G.LA (G.fst E))
    (chartPullTwist (GlobalTheory.chartPullPull G.L₂ _) (GlobalTheory.chartPullPull G.L _) _)) (G.chartAdj₂ E j) (G.chartAdj E j)
    (fun t => ⟨(t.1 PUnit.unit, t.2.1 PUnit.unit, t.2.2.1 PUnit.unit, t.2.2.2 PUnit.unit), rfl, rfl, rfl⟩)
    _ le_top _ f).trans ?_
  exact congrArg (fun s => ProdChart.mul _ s _) (pullChart_ofSec _ _ _ G.e)
end GlobalTheory.HilbertSamuel.Geo
