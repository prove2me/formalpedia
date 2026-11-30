-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:11.442975+00:00
-- url     : https://prove2.me/submissions/d48bd0c1-6e91-48fb-b9bb-ec44ae635511

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
variable {PD} (L1 : WeaklyAdmissibleFiltrations.Lattice (O := O) (charRep (cycLL PD LL)))
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
theorem _root_.solution {X : Type} [TopologicalSpace X] [CompactSpace X] [IsTopologicalRing LL] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O LL] {ϖ : O} (hϖ : Irreducible ϖ)
    (hop : IsOpen (Set.range (algebraMap O LL))) {z : X → LL} (hz : Continuous z) :
    ∃ s : ℕ, ∀ x, algebraMap O LL ϖ ^ s * z x ∈ Set.range (algebraMap O LL) := by
  let U : ℕ → Set LL := fun n => {y | algebraMap O LL ϖ ^ n * y ∈ Set.range (algebraMap O LL)}
  have hU : ∀ n, IsOpen (U n) := fun n => hop.preimage (continuous_const.mul continuous_id)
  have hmono : Monotone U := by
    refine monotone_nat_of_le_succ fun n y hy => ?_
    obtain ⟨o, ho⟩ := hy
    refine ⟨ϖ * o, ?_⟩
    rw [map_mul, ho, pow_succ]
    ring
  have hcov : Set.range z ⊆ ⋃ n, U n := by
    intro y _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) y
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
    have hb1 : algebraMap O LL b ≠ 0 := fun h0 =>
      hb0 (IsFractionRing.injective O LL (h0.trans (map_zero _).symm))
    refine Set.mem_iUnion.2 ⟨n, (u : O) * a, ?_⟩
    have hu' : algebraMap O LL b * algebraMap O LL (u : O) = algebraMap O LL ϖ ^ n := by
      rw [← map_mul, hu, map_pow]
    rw [← hu', map_mul]
    field_simp
  obtain ⟨s, hs⟩ := (isCompact_range hz).elim_directed_cover U hU hcov hmono.directed_le
  exact ⟨s, fun x => hs ⟨x, rfl⟩⟩
end GlobalTheory.CompanionTheory.LocDual.CobDetect
