-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.algebraMap_openEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:39:13.918164+00:00
-- url     : https://prove2.me/submissions/b587878f-1f21-49c0-94f0-68134444ec6f

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_b6.Thm_PI_UnitaryGroupMassFormula_FinExtTop_algebraMap_mem_fracB
import Theorems.hex_d4.hex_f2.Thm_PI_UnitaryGroupMassFormula_FinExtTop_fracB_basis
import Theorems.hex_7f.hex_37.Thm_PI_UnitaryGroupMassFormula_FinExtTop_mem_fracB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [TopologicalSpace O]
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution (hA : IsAdic (IsLocalRing.maximalIdeal O)) :
    @Topology.IsOpenEmbedding O (FractionRing O) _ (fracTopology O) (algebraMap O (FractionRing O)) := by
  letI := fracTopology O
  have hm : ∀ n : ℕ, ((IsLocalRing.maximalIdeal O ^ n : Ideal O) : Set O) = {x | unif O ^ n ∣ x} := by
    intro n
    ext x
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer (unif O)).1 (unif_irr O), Ideal.span_singleton_pow,
      SetLike.mem_coe, Ideal.mem_span_singleton]
    rfl
  have hB := PI.UnitaryGroupMassFormula.FinExtTop.fracB_basis (unif_irr O)
  have hR := hB.toRing_subgroups_basis
  set f := algebraMap O (FractionRing O) with hf
  have hnK := hR.hasBasis_nhds
  have hnO := hA.hasBasis_nhds
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    refine ((hnO x).tendsto_iff (hnK (f x))).2 fun i _ => ⟨i, trivial, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hm] at hz
    show f (x + z) - f x ∈ PI.UnitaryGroupMassFormula.FinExtTop.fracB (unif O) i
    rw [map_add, add_sub_cancel_left]
    exact PI.UnitaryGroupMassFormula.FinExtTop.algebraMap_mem_fracB.2 hz
  have hopen : IsOpenMap f := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    refine Filter.le_map fun s hs => ?_
    obtain ⟨n, -, hn⟩ := (hnO x).mem_iff.1 hs
    refine Filter.mem_of_superset ((hnK (f x)).mem_of_mem (i := n) trivial) ?_
    intro b hb
    obtain ⟨c, hc⟩ := PI.UnitaryGroupMassFormula.FinExtTop.mem_fracB.1 (show b - f x ∈ PI.UnitaryGroupMassFormula.FinExtTop.fracB (unif O) n from hb)
    refine ⟨x + c * unif O ^ n, hn ⟨c * unif O ^ n, ?_, rfl⟩, ?_⟩
    · rw [hm]
      exact Dvd.intro_left c rfl
    · rw [map_add, ← hc, add_sub_cancel]
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont
    (IsFractionRing.injective O (FractionRing O)) hopen
end Formalism.MainNotions.N.K.Topo
