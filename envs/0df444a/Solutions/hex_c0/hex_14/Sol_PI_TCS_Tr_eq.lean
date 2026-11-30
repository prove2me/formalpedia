-- Prove2me | solution 1 for PI.TCS.Tr.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:32:08.380229+00:00
-- url     : https://prove2.me/submissions/57382ecc-b202-4de6-bdc7-72fada5952aa

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {γ : S.V ≃ₗ[E] S.V}
namespace PI.TCS
namespace Tr
theorem _root_.solution {A₂ A B₂ B : Submodule (𝓞 E) S.V} (hA : Tr γ A₂ A) (hB : Tr γ B₂ B) (h : A = B) :
    A₂ = B₂ := by
  ext v
  rw [hA, hB, h]
end Tr
end PI.TCS
