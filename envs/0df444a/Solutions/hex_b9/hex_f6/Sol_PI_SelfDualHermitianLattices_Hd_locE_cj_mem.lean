-- Prove2me | solution 1 for PI.SelfDualHermitianLattices.Hd.locE_cj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:13.227899+00:00
-- url     : https://prove2.me/submissions/ca6fb1a2-3546-4def-8109-8278aa663f71

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta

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
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.SelfDualHermitianLattices.Hd
theorem _root_.solution (L : LocE F E) {x : E} (hx : x ∈ L.O) : L.cj x ∈ L.O := by
  rw [L.O_def] at hx ⊢
  exact hx.map ((L.cj : E →ₐ[F] E).restrictScalars 𝒪[F])
end PI.SelfDualHermitianLattices.Hd
