-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.isLatIn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:24:56.233644+00:00
-- url     : https://prove2.me/submissions/f952dde3-5842-4bc6-ae46-dffdd0f51902

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe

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
theorem _root_.solution {R W : Type} [CommRing R] [IsDomain R] [AddCommGroup W] [Module R W]
    {M V : Submodule R W} (h : IsLatIn M V) {c : R} (hc : c ≠ 0) :
    IsLatIn (M.map (c • LinearMap.id)) V := by
  refine ⟨h.1.map _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact V.smul_mem c (h.2.1 hx)
  · obtain ⟨d, hd, hy⟩ := h.2.2 x hx
    exact ⟨c * d, mul_ne_zero hc hd, d • x, hy, (mul_smul c d x).symm⟩
end GlobalTheory.ExportFromInputs
