-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.fock_lattice_iff_monomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:11.93427+00:00
-- url     : https://prove2.me/submissions/488e26b7-7b34-4ca2-800d-5443160d4ed6

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_83.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_fock_lattice_iff_coeff
import Theorems.hex_8f.hex_fd.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_monomial_iff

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hV : ValuationProperties p O) {σ : Type} (F : MvPolynomial σ (KK O)) :
    InBB (O := O) p F ↔ ∀ m, InBB (O := O) p (monomial m (F.coeff m)) := by
  rw [mem_fock_lattice_iff_coeff hV]
  exact forall_congr' fun m => (fock_lattice_monomial_iff hV m _).symm
end Formalism.MainNotions.G.GLWeightTheory
