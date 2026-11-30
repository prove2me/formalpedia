-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:08.760613+00:00
-- url     : https://prove2.me/submissions/ad66788c-0c43-4498-b479-2496db1033b6

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_af.hex_8e.Thm_Formalism_MainNotions_G_GLWeightTheory_generatedSubmodule_le_of_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hFin : PolynomialLocallyFinite) (G : MvPolynomial (ι × Fin n) R) :
    FiniteDimensional R (generatedSubmodule (glOps R n LL S) G) := by
  obtain ⟨T, hT1, hxT, hT2⟩ := hFin R ι LL n S G
  exact Submodule.finiteDimensional_of_le (generatedSubmodule_le_of_stable hT2 hxT)
end Formalism.MainNotions.G.GLWeightTheory
