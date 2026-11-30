-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.top_le_specMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:56.639161+00:00
-- url     : https://prove2.me/submissions/99026bdc-5f27-47d6-80c7-f53bf693ead6

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_fd.hex_7a.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_fromSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O : Type} [CommRing O] {X : Scheme.{0}} {V : X.Opens}
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (hV : IsAffineOpen V) {B : Type} [CommRing B] (g : Γ(X, V) →+* B) :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec) ⁻¹ᵁ V := by
  intro x _
  exact top_le_fromSpec hV (show _ ∈ (⊤ : (Spec Γ(X, V)).Opens) from trivial)
end GlobalTheory.CompanionTheory.ChartAlg
