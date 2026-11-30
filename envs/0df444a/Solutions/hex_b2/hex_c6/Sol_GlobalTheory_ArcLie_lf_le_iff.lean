-- Prove2me | solution 1 for GlobalTheory.ArcLie.lf_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:44.576959+00:00
-- url     : https://prove2.me/submissions/0249f4a0-85ec-43c8-9c02-a4801aed9dec

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_12.hex_9d.Thm_GlobalTheory_ArcLie_le_iff_fst
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_ArcLie_fst_lift
import Theorems.hex_13.hex_38.Thm_GlobalTheory_ArcLie_lf_fst
import Theorems.hex_55.hex_95.Thm_GlobalTheory_ArcLie_lf_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
variable {S : Type} [CommRing S] [Algebra c.F S]
namespace GlobalTheory.ArcLie
theorem _root_.solution (y : FrPt Xo c S) (w) (hw : IsTanAt y.x w) (V : Y.t.G.left.Opens) :
    ⊤ ≤ (lf Y y w hw ≫ Y.m.φ) ⁻¹ᵁ V ↔ ⊤ ≤ unitAt Y (ptF y) ⁻¹ᵁ V := by
  rw [le_iff_fst, ← Category.assoc, fst_lift Y.m0.toSABMap.cart (ptF_fst y) _ (lf_snd Y y w hw)
    (by erw [lf_fst]; exact hw.2)]
  rfl
end GlobalTheory.ArcLie
