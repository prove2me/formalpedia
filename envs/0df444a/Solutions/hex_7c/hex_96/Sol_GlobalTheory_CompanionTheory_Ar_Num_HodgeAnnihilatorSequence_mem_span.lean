-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence.mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:04.032155+00:00
-- url     : https://prove2.me/submissions/8aa03d78-95e2-4dd7-8278-0f5ae28ceeb4

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_65.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembershipStatement
import Definitions.hex_f8.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeImageBaseChangeStatement
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodnessStatement
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_b8.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeImageLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
theorem _root_.solution {E : Type} [AddCommGroup E] [Module Ω E] (R : Subalgebra o Ω) {S : Set E} {e : E}
    (h : e ∈ S) : e ∈ spanOver R S :=
  AddSubgroup.subset_closure ⟨1, R.one_mem, e, h, (one_smul _ _).symm⟩
end GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
