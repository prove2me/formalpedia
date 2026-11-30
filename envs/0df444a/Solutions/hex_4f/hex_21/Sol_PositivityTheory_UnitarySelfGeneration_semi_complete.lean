-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.semi_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:19.399211+00:00
-- url     : https://prove2.me/submissions/e50a159b-149f-4d11-8110-f4f70f46f9fa

import Mathlib
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_f6.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGSemi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open IsLocalRing Polynomial
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsAdicComplete (maximalIdeal A) M where
  toIsHausdorff := inferInstance
  toIsPrecomplete := by
    rw [← AdicCompletion.of_surjective_iff]
    intro y
    obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal A) M y
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul r x =>
      obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A r
      refine ⟨r • x, ?_⟩
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
      exact (algebraMap_smul (AdicCompletion (maximalIdeal A) A) r _).symm
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
end PositivityTheory.UnitarySelfGeneration
