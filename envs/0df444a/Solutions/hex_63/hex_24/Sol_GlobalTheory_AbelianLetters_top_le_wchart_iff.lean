-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.top_le_wchart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:16:15.627972+00:00
-- url     : https://prove2.me/submissions/94b7636e-ccec-400c-87c1-f24bb41e8e98

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbelianLetters
variable {A : Type} [CommRing A] {X Y : Scheme.{0}}
variable {L : LB X} {K : Type} [Fintype K] {ε : K → ℤ}
namespace GlobalTheory.AbelianLetters
theorem _root_.solution {Z : Scheme.{0}} (φ : K → (Y ⟶ X)) (h : Z ⟶ Y) (j : K → L.ι) :
    ⊤ ≤ LB.wchart L (fun k => h ≫ φ k) j ↔ ⊤ ≤ h ⁻¹ᵁ LB.wchart L φ j :=
  ⟨fun H _ hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (H hy) k,
    fun H _ hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (H hy) k⟩
end GlobalTheory.AbelianLetters
