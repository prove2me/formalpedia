-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.cob_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:06:25.901809+00:00
-- url     : https://prove2.me/submissions/6d0e6a8c-8af4-4235-b8ef-f12edab18f6e

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_00.hex_d5.Thm_GlobalTheory_ZH_TwSec_cob_iso
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div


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
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (χ χ' : E.X) : Cob (fun p : ((E.O (χ + χ')).L.ι × (E.O χ).L.ι) × (E.O χ').L.ι =>
      (E.O (χ + χ')).L.U p.1.1 ⊓ (E.O χ).L.U p.1.2 ⊓ (E.O χ').L.U p.2)
    (fun y p q => tr (E.O (χ + χ')).L (𝟙 _) y p.1.1 q.1.1 * (tr (E.O χ).L (𝟙 _) y p.1.2 q.1.2)⁻¹ *
      (tr (E.O χ').L (𝟙 _) y p.2 q.2)⁻¹) :=
  (cob_iso (E.addIso χ χ')).congr fun y p q hp hq =>
    congrArg (· * _) (gm_div _ _ (𝟙 _) y p.1 q.1 ⟨hp.1, hq.1⟩).symm
end GlobalTheory.ZH.TwSec
