-- Prove2me | solution 1 for GlobalTheory.T.torus_flag_unit_weight_bundles_nef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:59:26.454997+00:00
-- url     : https://prove2.me/submissions/3840da16-d594-4365-8787-3c65073df596

import Mathlib
import Definitions.hex_8e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFlagUnitWeightBundlesNef
import Definitions.hex_f0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLastAddGaps
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_53.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFlagUnitWeightBundlesNefStatement
import Theorems.hex_bb.hex_8b.Thm_GlobalTheory_NefUnit_isNef_unitWt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi)
open GlobalTheory.HSApp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses₂ → GlobalTheory.Published.NefNumerics → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (TF : TorFlag Xo c) (Z : Comp Xo c), FnAlgClosed Xo c → ∀ τ : Psi H, letI := algebraΓOfHom (str₀ TF.X Z); IsNef c.F (L₀ TF.X Z (GlobalTheory.NefWt.unitWt τ 1)) ∧ IsNef c.F (L₀ TF.X Z (GlobalTheory.NefWt.unitWt τ (-1))) := by
  first | exact @GlobalTheory.NefUnit.isNef_unitWt | exact GlobalTheory.NefUnit.isNef_unitWt | (intros; apply GlobalTheory.NefUnit.isNef_unitWt <;> assumption)
end _root_.GlobalTheory.T
