-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.projTrace_id_of_rankAtStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:08.943241+00:00
-- url     : https://prove2.me/submissions/17fa6458-e3d7-40ff-acb0-dac3b3bc79c9

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Theorems.hex_be.hex_c4.Thm_GlobalTheory_HodgeCoh_projTrace_eq_trace
import Theorems.hex_08.hex_47.Thm_GlobalTheory_HodgeCoh_projTrace_of_isBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
variable {R M}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {d : ℕ} (h : ∀ p, Module.rankAtStalk (R := R) M p = d) :
    projTrace R M LinearMap.id = d := by
  refine Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P hP ↦ ?_
  rw [Algebra.linearMap_apply, Algebra.linearMap_apply]
  have hb := IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P)
    (LocalizedModule.mkLinearMap P.primeCompl M)
  have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  rw [← projTrace_of_isBaseChange hb LinearMap.id LinearMap.id (fun _ ↦ rfl), projTrace_eq_trace,
    LinearMap.trace_id, map_natCast, ← h ⟨P, hP.isPrime⟩]
  rfl
end GlobalTheory.HodgeCoh
