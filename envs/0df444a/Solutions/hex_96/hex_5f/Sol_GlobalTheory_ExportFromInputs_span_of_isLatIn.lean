-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.span_of_isLatIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:50:29.323637+00:00
-- url     : https://prove2.me/submissions/bd5f13c1-4963-4a40-9ea9-b0a8957e5de1

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution {R W : Type} [CommRing R] [IsDomain R] [AddCommGroup W] [Module (FractionRing R) W]
    [Module R W] [IsScalarTower R (FractionRing R) W] {L : Submodule R W} {V : Submodule (FractionRing R) W}
    (h : IsLatIn L (V.restrictScalars R)) : Submodule.span (FractionRing R) (L : Set W) = V := by
  refine le_antisymm (Submodule.span_le.2 h.2.1) fun x hx => ?_
  obtain ⟨c, hc, hx⟩ := h.2.2 x hx
  have hc' : algebraMap R (FractionRing R) c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hc
  have : x = (algebraMap R (FractionRing R) c)⁻¹ • (c • x) := by
    rw [← algebraMap_smul (FractionRing R) c x, inv_smul_smul₀ hc']
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
end GlobalTheory.ExportFromInputs
