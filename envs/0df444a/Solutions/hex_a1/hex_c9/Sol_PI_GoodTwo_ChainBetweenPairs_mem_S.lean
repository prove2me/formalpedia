-- Prove2me | solution 1 for PI.GoodTwo.ChainBetweenPairs.mem_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:54.167727+00:00
-- url     : https://prove2.me/submissions/f79b2fa9-48bc-4dcc-8b07-14abe96bff95

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)
namespace PI.GoodTwo.ChainBetweenPairs
theorem _root_.solution {L : PeriodPair} {π : ℂ} {i : ℕ} {z : ℂ} :
    z ∈ S L π i ↔ π * z ∈ L.lattice ∧ (2 : ℂ) ^ i * z ∈ L.lattice := Iff.rfl
end PI.GoodTwo.ChainBetweenPairs
