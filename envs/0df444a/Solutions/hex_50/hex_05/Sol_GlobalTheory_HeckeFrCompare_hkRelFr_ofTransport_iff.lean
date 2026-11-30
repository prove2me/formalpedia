-- Prove2me | solution 1 for GlobalTheory.HeckeFrCompare.hkRelFr_ofTransport_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:34.605157+00:00
-- url     : https://prove2.me/submissions/e6330902-4157-45f8-b6d9-6efd40d8700f

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeFr
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FibrePushforward
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Theorems.hex_2d.hex_22.Thm_GlobalTheory_HeckeFrCompare_hkRelFr_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {c : Coeff l} {𝔓 : Ideal (𝓞 E)} {p : ℕ}
namespace GlobalTheory.HeckeFrCompare
theorem _root_.solution (h : IsSplitOff l 𝔓 p) (i : ℕ) (tr : Transport Xo c) (Ω : Type) [Field Ω]
    [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω) (C : hkKer (Xo := Xo) 𝔓 p i Ω y) (z : FrPt Xo c Ω) :
    hkRelFr 𝔓 p i (ofTransport tr) Ω y C z ↔ IsHeckePt Xo c tr h i Ω y C z :=
  hkRelFr_iff h i _ tr Ω y C z fun _ => Iff.rfl
end GlobalTheory.HeckeFrCompare
