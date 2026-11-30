-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Descent.descentSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:57:07.355029+00:00
-- url     : https://prove2.me/submissions/8f15b4fb-96ef-4b1f-9763-85dc01b9ffe1

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_49.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteCover
import Theorems.hex_0a.hex_55.Thm_GlobalTheory_CompanionTheory_Descent_resSys_qiso
import Theorems.hex_0d.hex_70.Thm_GlobalTheory_CompanionTheory_Descent_isAffineOpen_inf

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Descent
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Sp R)
variable {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
namespace GlobalTheory.CompanionTheory.Descent
theorem _root_.solution : CxSt → HtpySt → QCalcSt → FubiniSt → AffAcycSt → DescentSt :=
  fun hCx hHt hQ hFub hA R _ X s hs P _ S ↦
    resSys_qiso s (isAffineOpen_inf s hs) hCx hHt hQ hFub hA S
end GlobalTheory.CompanionTheory.Descent
