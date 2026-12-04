-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.star_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:15:22.201247+00:00
-- url     : https://prove2.me/submissions/2392654d-35da-45be-9561-2a2ec65f8e01

import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CharSingle
import Definitions.hex_b6.hex_95.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_LineOfSpans
import Definitions.hex_27.hex_aa.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MulIntegerMemBaseLattice
import Theorems.hex_99.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_star_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Ker.Base D cc δ)
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (r : 𝓞 D.host.E) : ∃ r' : 𝓞 D.host.E, (r' : D.host.E) = star (r : D.host.E) :=
  ⟨Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.conjO D r, by rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.star_conj]; rfl⟩
end Formalism.L2.PairingIndexBounds.Eq.J
