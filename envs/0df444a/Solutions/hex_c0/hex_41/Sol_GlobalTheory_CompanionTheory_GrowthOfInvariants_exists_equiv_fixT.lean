-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.exists_equiv_fixT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:26.689782+00:00
-- url     : https://prove2.me/submissions/ebf86b35-efb9-47d0-a435-0c6755e3284e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_1f.hex_14.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_exists_smul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_f8.Thm_UpperTheory_Reformulated_B_ExistsSmulMemBis_exists_smul_mem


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
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] :
    Nonempty (↥(fixT A LA) ≃ₗ[O] (Fin (finrank LL ↥(H0V A.ρ)) → O)) := by
  haveI : Module.Finite O ↥LA.T := Module.Finite.iff_fg.mpr LA.fg
  haveI := LA.free
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.finBasis O ↥LA.T) (fixT A LA)
  let f : ↥(fixT A LA) →ₗ[O] A.V := LA.T.subtype ∘ₗ (fixT A LA).subtype
  let bv : Fin n → A.V := f ∘ b
  have hker : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LA.T.injective_subtype.comp (fixT A LA).injective_subtype)
  have hli : LinearIndependent O bv := b.linearIndependent.map' f hker
  have hli' : LinearIndependent LL bv := (LinearIndependent.iff_fractionRing O LL).mp hli
  have hspan : Submodule.span LL (Set.range bv) = H0V A.ρ := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    · intro v hv
      obtain ⟨a, ha, hav⟩ := exists_smul_mem A LA v
      have hm : (⟨a • v, hav⟩ : ↥LA.T) ∈ fixT A LA := ((H0V A.ρ).restrictScalars O).smul_mem a hv
      let m : ↥(fixT A LA) := ⟨⟨a • v, hav⟩, hm⟩
      have h1 : f m ∈ Submodule.span O (Set.range bv) := by
        have := Submodule.mem_map_of_mem (f := f)
          (show m ∈ Submodule.span O (Set.range b) by rw [b.span_eq]; trivial)
        rwa [Submodule.map_span, ← Set.range_comp] at this
      have h2 := Submodule.span_subset_span O LL (Set.range bv) h1
      have ha1 : algebraMap O LL a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O LL)).mpr ha
      have h3 : v = (algebraMap O LL a)⁻¹ • f m := by
        change v = (algebraMap O LL a)⁻¹ • (a • v)
        rw [← algebraMap_smul LL a v, smul_smul, inv_mul_cancel₀ ha1, one_smul]
      rw [h3]
      exact Submodule.smul_mem _ _ h2
  have hn : finrank LL ↥(H0V A.ρ) = n := by
    rw [← hspan, finrank_span_eq_card hli', Fintype.card_fin]
  rw [hn]
  exact ⟨b.equivFun⟩
end GlobalTheory.CompanionTheory.GrowthOfInvariants
