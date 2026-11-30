-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tens_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:50.88006+00:00
-- url     : https://prove2.me/submissions/b57b132e-e71c-44fe-8625-ab01ed16114e

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Theorems.hex_cc.hex_4c.Thm_Formalism_IndefR_Eqv_G5_tens_homeo
import Theorems.hex_d9.hex_e7.Thm_Formalism_IndefR_Eqv_G5_tens_ring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] (hE : Module.finrank F E = 2) :
    IsTopologicalRing (R ⊗[F] E) ∧ T2Space (R ⊗[F] E) ∧ LocallyCompactSpace (R ⊗[F] E) ∧
      SecondCountableTopology (R ⊗[F] E) ∧ BorelSpace (R ⊗[F] E) := by
  obtain ⟨e⟩ := tens_homeo (E := E) R hE
  exact ⟨tens_ring R hE, e.isEmbedding.t2Space, e.isClosedEmbedding.locallyCompactSpace,
    e.isEmbedding.isInducing.secondCountableTopology, ⟨rfl⟩⟩
end Formalism.IndefR.Eqv.G5
