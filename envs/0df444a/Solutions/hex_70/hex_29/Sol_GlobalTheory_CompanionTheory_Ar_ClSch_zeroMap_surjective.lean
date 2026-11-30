-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.zeroMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:10:06.987196+00:00
-- url     : https://prove2.me/submissions/4d9a46c0-bad7-48ca-a399-b0e04bbdfb70

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_30.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_of_mem
import Theorems.hex_bd.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_mem_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution : Function.Surjective (zeroMap (o := o) (x := x)) := by
  rintro ⟨a, ha⟩
  have h0 : ev a ∈ coordSpan o x ^ 0 := ev_mem_pow ha
  rw [pow_zero, Submodule.mem_one] at h0
  obtain ⟨r, hr⟩ := h0
  refine ⟨r, Subtype.ext (Subtype.ext ?_)⟩
  have h1 := coe_eq_monomial ha
  rw [← ev_of_mem ha, ← hr] at h1
  change algebraMap o (Polynomial Ω) r = _
  rw [h1, Polynomial.algebraMap_apply]
  rfl
end GlobalTheory.CompanionTheory.Ar.ClSch
