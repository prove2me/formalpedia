-- Prove2me | solution 1 for GlobalTheory.Ord2.htc_ht_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T18:05:34.260979+00:00
-- url     : https://prove2.me/submissions/c5eaa003-992d-421c-bb75-bab62dc2ab21

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTwoCocycleReciprocityTrivialAtLastPlaceStatement
import Definitions.hex_fb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishesStatement
import Definitions.hex_0c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRootsStatement
import Definitions.hex_9d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAuxiliaryPrimeFrobeniusNearCommutatorStatement
import Definitions.hex_65.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryModStatement
import Definitions.hex_84.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlaceStatement
import Definitions.hex_f8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterPrimeConductorDegreePrimePowStatement
import Definitions.hex_25.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairingLocallyConstantStatement
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalConditionsIndependentOfPlaceOverStatement
import Definitions.hex_23.hex_12.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOfNatCastMem
import Definitions.hex_fc.hex_12.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CongruenceMulOfUnitFactor
import Definitions.hex_44.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfFinTwo
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne
import Definitions.hex_ca.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenKerAndIsLocallyConstant
import Definitions.hex_42.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColRepApplyOfOne
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixesRootOfUnity
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyUnramifiedLift
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_82.hex_49.Thm_GlobalTheory_FinTwoMembership_ht_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2
theorem _root_.solution (c : Coef l) (W : R2 Ω l) (y z : G ℚ Ω → Fin 2 → Qbar l) (u : G ℚ Ω → Qbar l)
    (hO : ∀ s i j, mat W s i j ∈ c.O) (hyO : ∀ s i, y s i ∈ c.O) (hzO : ∀ s i, z s i ∈ c.O) (huO : ∀ s, u s ∈ c.O)
    (s : G ℚ Ω) : ht W y z u s ∈ c.O :=
  _root_.GlobalTheory.FinTwoMembership.ht_mem c W y z u hO hyO hzO huO s
end GlobalTheory.Ord2
