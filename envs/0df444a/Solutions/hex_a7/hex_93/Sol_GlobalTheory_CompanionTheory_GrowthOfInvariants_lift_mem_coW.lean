-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.lift_mem_coW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:54:38.757017+00:00
-- url     : https://prove2.me/submissions/89504d1f-4c39-486d-a0ad-d95e47d002db

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_ac.hex_7c.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_inv_smul_smul_tower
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
theorem _root_.solution [IsDomain O] [IsFractionRing O LL] {a : O} (ha : a ≠ 0) (t : ↥LA.T)
    (ht : ∀ g, actT LA g t - t ∈ (Ideal.span {a} • ⊤ : Submodule O ↥LA.T)) :
    (algebraMap O LL a)⁻¹ • (t : A.V) ∈ coW A LA := by
  intro g
  obtain ⟨y, hy⟩ := mem_span_smul_top.mp (ht g)
  have h1 : A.ρ g (t : A.V) - t = a • (y : A.V) := congrArg Subtype.val hy
  rw [map_smul, ← smul_sub, h1, inv_smul_smul_tower A ha]
  exact y.2
end GlobalTheory.CompanionTheory.GrowthOfInvariants
