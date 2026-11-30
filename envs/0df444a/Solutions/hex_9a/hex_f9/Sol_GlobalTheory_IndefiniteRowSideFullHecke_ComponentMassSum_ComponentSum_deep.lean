-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum.ComponentSum.deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:43.636135+00:00
-- url     : https://prove2.me/submissions/f69bc1e9-6e29-472b-a070-33718842483d

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
open NumberField IsDedekindDomain MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions
  Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt
open scoped TensorProduct
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (V : (c.F →+* ℂ) → HSp D)
  (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
namespace ComponentSum
theorem _root_.solution (h : ComponentSum) : ComponentSumDeep :=
  fun D _ _ H Dw l Xo c U dict _ _ _ _ _ _ _ hc => h D H Dw l Xo c _ U _ dict hc
end ComponentSum
end GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
