-- Prove2me | solution 1 for GlobalTheory.FactorDepth.le_nuPInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:11.170463+00:00
-- url     : https://prove2.me/submissions/d396d6a3-c482-4638-b987-5a5ba25891e9

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_45.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBound
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa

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
open GlobalTheory GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.LawLog
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable [StarRing (𝓞 E)] {p : ℕ} [Fact p.Prime]
variable {cls : ∀ (T : CDVR) (io : c.F →+* T.Fr), IntFr Xo c T io → Prop} {la : PointsOfFlagModel.abelian₂ p c} {cx : Lt1 Dw → ℕ}
namespace GlobalTheory.FactorDepth
theorem _root_.solution {r : EReal} (h : ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la.1 T.V io e →
    ∀ y : IntFr Xo c T io, cls T io y → r ≤ nuP p y cx) : r ≤ nuPInf cls la cx :=
  le_iInf fun T => le_iInf fun io => le_iInf fun e => le_iInf fun ho => le_iInf₂ (h T io e ho)
end GlobalTheory.FactorDepth
