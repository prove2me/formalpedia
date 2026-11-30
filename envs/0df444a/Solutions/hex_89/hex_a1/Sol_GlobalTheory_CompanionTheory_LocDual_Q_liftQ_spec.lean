-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Q.liftQ_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:42:03.290958+00:00
-- url     : https://prove2.me/submissions/ce69750f-6e0e-470c-ad02-1cf49c3e04cb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q
variable {G : Type} [Group G] {LL O V : Type} [Field LL] [CommRing O] [Algebra O LL] [AddCommGroup V] [Module LL V]
  [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
namespace GlobalTheory.CompanionTheory.LocDual.Q
theorem _root_.solution (L : Lattice (O := O) ρ) (I : Submodule O ↥L.T) (w : ↥L.T ⧸ I) :
    ∃ t : ↥L.T, (t : V) = LocalSituation.liftQ L I w ∧ Submodule.Quotient.mk t = w :=
  ⟨_, rfl, (Submodule.Quotient.mk_surjective I w).choose_spec⟩
end GlobalTheory.CompanionTheory.LocDual.Q
