-- Prove2me | solution 1 for GlobalTheory.HSKerRes.ger_comb_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:58:44.862313+00:00
-- url     : https://prove2.me/submissions/af22e134-ee2d-4e90-af3e-f741d2a8f68c

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwistStatement
import Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRegularSequenceOfCommonZerosStatement
import Definitions.hex_26.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalCombinationOfLocalRegularIdealStatement
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedSectionChartCoords
import Theorems.hex_ed.hex_b1.Thm_GlobalTheory_Adelic_LinSys_ofSec_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory GlobalTheory.HSKerRes
variable {K : Type} [Field K] [NumberField K] (G : Geo K)
namespace GlobalTheory.HSKerRes
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → K) (u : ι → Fin G.N → K) (j : G.L.ι) (y : G.Y) (hj : y ∈ G.L.U j) :
    ger y hj ((G.comb (∑ i, a i • u i)).f j) = ∑ i, H0.const G.str y (a i) * ger y hj ((G.comb (u i)).f j) := by
  have key (v : Fin G.N → K) : H0.ofSec G.str ⊤ (G.comb v) =
      Fintype.linearCombination K (fun c => H0.ofSec G.str ⊤ (G.b c)) v := G.ofSec_comb ⊤ v
  rw [← H0.germ_ofSec (p := G.str) j y (TopologicalSpace.Opens.mem_top y) hj, key, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, H0.germ_smul, ← key, H0.germ_ofSec]
end GlobalTheory.HSKerRes
