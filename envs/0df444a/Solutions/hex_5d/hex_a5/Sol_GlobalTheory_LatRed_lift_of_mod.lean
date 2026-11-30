-- Prove2me | solution 1 for GlobalTheory.LatRed.lift_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:22:14.992005+00:00
-- url     : https://prove2.me/submissions/86961942-fe15-42bc-968d-c29fee8843d5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2LocalStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_09.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCocyclesFinitelyGeneratedModPrime
import Theorems.hex_79.hex_a5.Thm_GlobalTheory_LatRed_cob_apply
import Theorems.hex_a2.hex_53.Thm_GlobalTheory_LatRed_representationCoboundary_mem_continuousCocycles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.LatRed
variable {G : Type} [Group G] [TopologicalSpace G] {LL O V : Type} [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
namespace GlobalTheory.LatRed
theorem _root_.solution (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (hcont : ∀ x, Continuous fun g => ρ g x)
    (ϖ : O) (hϖ : algebraMap O LL ϖ ≠ 0) (d : ↥(Formalism.WeaklyAdmissibleFiltrations.latticeCocycles L)) (x : V) (hx : x ∈ L.T)
    (hd : ∀ g, ∃ u : ↥L.T, ϖ • (u : V) = (d : G → V) g - (ρ g x - x)) :
    ∃ c' : ↥(Formalism.WeaklyAdmissibleFiltrations.latticeCocycles L), ((d : G → V) - ϖ • (c' : G → V)) ∈ Formalism.WeaklyAdmissibleFiltrations.latticeCoboundaries L := by
  have hdZ : (d : G → V) ∈ Formalism.WeaklyAdmissibleFiltrations.continuousCocycles ρ := (Submodule.mem_inf.1 d.2).1
  let f : G → V := (algebraMap O LL ϖ)⁻¹ • ((d : G → V) - Formalism.WeaklyAdmissibleFiltrations.cob ρ x)
  have hf : ∀ g, f g = (algebraMap O LL ϖ)⁻¹ • ((d : G → V) g - (ρ g x - x)) := fun g => rfl
  have hfZ : f ∈ Formalism.WeaklyAdmissibleFiltrations.continuousCocycles ρ :=
    (Formalism.WeaklyAdmissibleFiltrations.continuousCocycles ρ).smul_mem _ ((Formalism.WeaklyAdmissibleFiltrations.continuousCocycles ρ).sub_mem hdZ (representationCoboundary_mem_continuousCocycles hcont x))
  have hfT : ∀ g, f g ∈ L.T := by
    intro g
    obtain ⟨u, hu⟩ := hd g
    rw [hf, ← hu, ← algebraMap_smul LL ϖ (u : V), smul_smul, inv_mul_cancel₀ hϖ, one_smul]
    exact u.2
  refine ⟨⟨f, Submodule.mem_inf.2 ⟨hfZ, Submodule.mem_pi.2 fun g _ => hfT g⟩⟩, ?_⟩
  refine Submodule.mem_map.2 ⟨x, hx, funext fun g => ?_⟩
  change Formalism.WeaklyAdmissibleFiltrations.cob ρ x g = (d : G → V) g - ϖ • f g
  rw [hf, ← algebraMap_smul LL ϖ, smul_smul, mul_inv_cancel₀ hϖ, one_smul, cob_apply]
  abel
end GlobalTheory.LatRed
