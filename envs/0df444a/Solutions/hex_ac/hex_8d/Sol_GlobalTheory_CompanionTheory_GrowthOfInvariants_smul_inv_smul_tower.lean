-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.smul_inv_smul_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:44.714828+00:00
-- url     : https://prove2.me/submissions/b16a1da9-ab43-47a5-80a1-e532357e61f5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthOfInvariants
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
  (A : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ)
namespace GlobalTheory.CompanionTheory.GrowthOfInvariants
theorem _root_.solution [IsDomain O] [IsFractionRing O LL] {a : O} (ha : a ≠ 0) (v : A.V) :
    a • ((algebraMap O LL a)⁻¹ • v) = v := by
  have ha1 : algebraMap O LL a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O LL)).mpr ha
  rw [← algebraMap_smul LL a, smul_smul, mul_inv_cancel₀ ha1, one_smul]
end GlobalTheory.CompanionTheory.GrowthOfInvariants
