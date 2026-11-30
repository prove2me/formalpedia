-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.derivation_of_valuation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:04.488612+00:00
-- url     : https://prove2.me/submissions/3c961599-6b92-4056-a764-5a95e77c45aa

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_46.hex_23.Thm_Formalism_MainNotions_G_Joints_derivation_valuation_at_prime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DerivativeDigitExpansion D)
    (hvk : ∀ (p : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], UniformizedDVR p O →
      ∀ (c : ℕ) (o : O), geQ (vK p ((p : KK O) ^ c * algebraMap O (KK O) o)) (c : ℝ)) :
    Formalism.MainNotions.PlaneGramData.adm6 D := by
  intro p O _ _ _ _ hS
  obtain ⟨⟨S⟩, n', hR⟩ := hS
  exact derivation_valuation_at_prime D h p hR.prime hR.five_le O (hvk p O S)
end Formalism.MainNotions.G.Joints
