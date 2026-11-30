-- Prove2me | solution 1 for PI.SelfDualHermitianLattices.Hd.QBasis.sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:08.656301+00:00
-- url     : https://prove2.me/submissions/9d60bb37-49c8-46e9-9743-f8f9bd26b74e

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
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
open scoped Classical
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.SelfDualHermitianLattices.Hd
namespace QBasis
theorem _root_.solution {L : LocE F E} (Q : QBasis L) :
    Q.ω * Q.ω = algebraMap F E (Q.t : F) * Q.ω - algebraMap F E (Q.n : F) := by
  have := Q.hn; rw [Q.hcj] at this; rw [← this]; ring
end QBasis
end PI.SelfDualHermitianLattices.Hd
