-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.supp_of_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:07:41.166927+00:00
-- url     : https://prove2.me/submissions/7245e0f5-38fe-4591-956d-06844e975329

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {A : Set σ} {F : MvPolynomial σ K} (hF : F ∈ supported K A) {a : σ →₀ ℕ}
    (ha : a ∈ F.support) : (a.support : Set σ) ⊆ A := by
  intro x hx
  rw [mem_supported] at hF
  exact hF ((mem_vars x).mpr ⟨a, ha, hx⟩)
end Formalism.MainNotions.ColumnSystems.Pf
