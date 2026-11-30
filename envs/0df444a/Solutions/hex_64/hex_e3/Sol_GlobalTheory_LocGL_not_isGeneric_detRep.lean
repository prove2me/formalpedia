-- Prove2me | solution 1 for GlobalTheory.LocGL.not_isGeneric_detRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:57:53.416803+00:00
-- url     : https://prove2.me/submissions/7f8f789e-1f56-4653-a012-05de2594a1fa

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_75.hex_ad.Thm_GlobalTheory_LocGL_not_isGenericFor_detRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
variable [TopologicalSpace k]
namespace GlobalTheory.LocGL
theorem _root_.solution (hN : 2 ≤ N) (χ : kˣ →* ℂˣ) : ¬ IsGeneric (detRep (Fin N) χ) := by
  unfold IsGeneric
  rintro ⟨ψ, -, h1, h⟩
  exact not_isGenericFor_detRep h1 hN χ h
end GlobalTheory.LocGL
