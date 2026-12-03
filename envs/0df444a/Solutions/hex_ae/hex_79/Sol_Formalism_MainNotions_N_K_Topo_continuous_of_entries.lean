-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.continuous_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:43:31.76042+00:00
-- url     : https://prove2.me/submissions/60324a8b-804d-494c-b5e3-be4678b3639c

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_0a.hex_f4.Thm_Formalism_MainNotions_N_K_Topo_t2Space_fractionRing_of_padicCoeff
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2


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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
variable {X' d : Type} [Fintype d] [DecidableEq d]
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution (ℓ : ℕ) (R' : Subalgebra O (X' → Matrix d d (FractionRing O)))
    [TopologicalSpace R'] [IsTopologicalAddGroup R'] (hO : PadicCoeff ℓ O) (hF : FracTop O)
    (hR : IsFGTop O R') {G : Type} [TopologicalSpace G] (u : G → R')
    (hu : ∀ x' a b, Continuous fun g => ((u g : R') : X' → Matrix d d (FractionRing O)) x' a b) :
    Continuous u := by
  have := hO.compact
  have := hR.t2
  have := hR.csmul
  have := hR.fg
  have := t2Space_fractionRing_of_padicCoeff ℓ hO hF
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O R'
  have hfc : Continuous f := LinearMap.continuous_on_pi f
  have hq : Topology.IsQuotientMap f := Topology.IsQuotientMap.of_surjective_continuous hf hfc
  haveI : CompactSpace R' := Function.Surjective.compactSpace hfc hf
  have hval : Continuous (fun a : R' => (a : X' → Matrix d d (FractionRing O))) := by
    rw [hq.continuous_iff]
    exact LinearMap.continuous_on_pi (R'.val.toLinearMap.comp f)
  have hemb := (hval.isClosedEmbedding Subtype.val_injective).isEmbedding
  rw [hemb.continuous_iff]
  refine continuous_pi fun x' => ?_
  exact continuous_pi fun a => continuous_pi fun b => hu x' a b
end Formalism.MainNotions.N.K.Topo
