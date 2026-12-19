-- Prove2me | solution 1 for UpperTheory.V.Th.Nm.cj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T11:05:34.247991+00:00
-- url     : https://prove2.me/submissions/f81596e2-31a0-45c8-9d19-47aa0a9f0fb7

import Definitions.hex_41.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdinaryHeckeAlgebraIntegral
import Definitions.hex_28.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_CjApply
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV Formalism.ConjugateSelfDual
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Nm
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
namespace UpperTheory.V.Th.Nm
theorem _root_.solution {G K : Type} [Group G] [CommRing K] (Q : GL (Fin n) K) (ρ : G →* GL (Fin n) K) (g : G) :
    cj Q ρ g = Q⁻¹ * ρ g * Q := by
  show Q⁻¹ * ρ g * Q⁻¹⁻¹ = Q⁻¹ * ρ g * Q
  rw [inv_inv]
end UpperTheory.V.Th.Nm
