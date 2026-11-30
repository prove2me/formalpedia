-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.IsProd.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:11.012683+00:00
-- url     : https://prove2.me/submissions/620a7846-b795-4602-91df-e572c28d7a2e

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_ZH_TwSec_Cob_descend
import Theorems.hex_e9.hex_f7.Thm_GlobalTheory_ZH_TwSec_cb_add
import Theorems.hex_99.hex_d8.Thm_GlobalTheory_ZH_TwSec_cob_add
import Theorems.hex_f6.hex_3b.Thm_GlobalTheory_ZH_TwSec_one_of
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {S Z : Scheme.{0}} (E : SplitExt S)
variable {E}
namespace GlobalTheory.ZH.TwSec
namespace IsProd
theorem _root_.solution {χ χ' : E.X} (h : IsProd E χ) (h' : IsProd E (χ + χ')) : IsProd E χ' := by
  let W : ((E.O χ').L.ι × E.ChartIdx) × (E.O χ).L.ι × (E.O (χ + χ')).L.ι → E.B.left.Opens := fun p =>
    (E.O χ').L.U p.1.1 ⊓ E.chart p.1.2 ⊓ ((E.O χ).L.U p.2.1 ⊓ (E.O (χ + χ')).L.U p.2.2)
  refine Cob.descend (W' := W) Prod.fst (fun _ => inf_le_left) (fun p y hy => ?_) (one_of E _) ?_
  · obtain ⟨a, ha⟩ := exists_chart (E.O χ).isLB y
    obtain ⟨b, hb⟩ := exists_chart (E.O (χ + χ')).isLB y
    exact ⟨(p, a, b), rfl, hy, ha, hb⟩
  refine (((cob_add E χ χ').refine (W' := W) (fun p => ((p.2.2, p.2.1), p.1.1)) fun p y hy => ⟨⟨hy.2.2, hy.2.1⟩, hy.1.1⟩).inv.mul
    ((Cob.refine (W' := W) h (fun p => (p.2.1, p.1.2)) fun p y hy => ⟨hy.2.1, hy.1.2⟩).inv.mul
      (Cob.refine (W' := W) h' (fun p => (p.2.2, p.1.2)) fun p y hy => ⟨hy.2.2, hy.1.2⟩))).congr fun y p q _ _ => ?_
  rw [cb_add]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end IsProd
end GlobalTheory.ZH.TwSec
