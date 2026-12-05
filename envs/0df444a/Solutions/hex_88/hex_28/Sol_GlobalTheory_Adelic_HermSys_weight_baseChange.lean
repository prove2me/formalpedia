-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.weight_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:56:27.103488+00:00
-- url     : https://prove2.me/submissions/13afe7b0-eacd-4139-87e8-5ba1ca0d003a

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Theorems.hex_ab.hex_98.Thm_GlobalTheory_CxPts_ev_appLE_of_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_0d.hex_51.Thm_P2M_GlobalTheory_Adelic_HermSys_weight___56984ab1adbb
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField Set MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.TopForm GlobalTheory.ChartGlue
open GlobalTheory
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory
namespace Adelic.HermSys
theorem _root_.solution (T : Adelic.HermSys F) (hb : T.BasePointFree) (hh : T.Hermitian)
    (hb' : (T.baseChange E).BasePointFree) (hh' : (T.baseChange E).Hermitian) {τ : E →+* ℂ}
    {m : CxPts (T.baseChange E).str τ → CxPts T.str (τ.comp (algebraMap F E))}
    (hm : ∀ z, (m z).1 = z.1 ≫ T.bcFst E) (i : (T.baseChange E).L.ι) {z : CxPts (T.baseChange E).str τ}
    (hz : z ∈ ptsIn _ τ ((T.baseChange E).L.U i)) :
    ((T.baseChange E).weight hb' hh' τ).φ i z =
      (T.weight hb hh (τ.comp (algebraMap F E))).φ (i PUnit.unit) (m z) := by
  rw [Adelic.HermSys.weight_φ, Adelic.HermSys.weight_φ]
  exact congrArg (fun v => Real.log (archSize (T.A (τ.comp (algebraMap F E))) v ^ 2)) (funext fun j =>
    ev_appLE_of_comp hm ((GlobalTheory.chartPullPull T.L (T.bcFst E)).le i) _ hz)
end Adelic.HermSys
end GlobalTheory
