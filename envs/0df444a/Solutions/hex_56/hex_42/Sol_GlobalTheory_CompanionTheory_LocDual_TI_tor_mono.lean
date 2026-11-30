-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.TI.tor_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:31:34.455054+00:00
-- url     : https://prove2.me/submissions/22a79e94-29cc-4c21-8046-7985877c3950

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_0b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstantStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_66.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsTorRange
import Theorems.hex_a4.hex_51.Thm_GlobalTheory_CompanionTheory_LocDual_TI_mem_tor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.TI
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] (T : Submodule O LL)
namespace GlobalTheory.CompanionTheory.LocDual.TI
theorem _root_.solution {ϖ : O} {r s : ℕ} (h : r ≤ s) : tor T ϖ r ≤ tor T ϖ s := fun q hq => by
  rw [mem_tor] at hq ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, mul_smul, hq, smul_zero]
end GlobalTheory.CompanionTheory.LocDual.TI
