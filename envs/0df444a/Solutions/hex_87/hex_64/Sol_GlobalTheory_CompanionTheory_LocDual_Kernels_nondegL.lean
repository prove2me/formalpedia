-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Kernels.nondegL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:14.706409+00:00
-- url     : https://prove2.me/submissions/b2413df5-4c86-433c-a57b-d149806e949b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Theorems.hex_16.hex_a2.Thm_GlobalTheory_CompanionTheory_LocDual_Kernels_right_kernel
import Theorems.hex_c9.hex_8c.Thm_GlobalTheory_T_cup_flip_continuous_cocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Kernels
namespace GlobalTheory.CompanionTheory.LocDual.Kernels
theorem _root_.solution : ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), DualD ((D.loc l).PD K) →
    CobLO ((D.loc l).PD K) → NondegL ((D.loc l).PD K) := by
  intro D l _ K hD hC
  unfold GlobalTheory.CompanionTheory.LocDual.NondegL
  intro LL _ _ _ O _ _ hO A A' P hP
  have h53 := GlobalTheory.T.cup_flip_continuous_cocycle D l K LL O hO A A' P hP
  refine ⟨fun a ha hab => ?_, fun b hb hab => right_kernel D l K hD hC LL O hO A A' P hP b hb hab⟩
  exact right_kernel D l K hD hC LL O hO A' A P.flip h53.1 a ha fun b hb => ((h53.2 a ha b hb).2.2.1).1 (hab b hb)
end GlobalTheory.CompanionTheory.LocDual.Kernels
