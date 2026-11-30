-- Prove2me | solution 1 for GlobalTheory.LocGL.isGeneric_iff_isGenericFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:30:04.235236+00:00
-- url     : https://prove2.me/submissions/6fdc0453-e17c-4a3f-8651-179f7d688cd9

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_2c.hex_48.Thm_GlobalTheory_LocGL_isGenericFor_iff_of_continuous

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
variable [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL
theorem _root_.solution {ψ : AddChar k Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (π : Representation ℂ (GL (Fin N) k) V) : IsGeneric π ↔ IsGenericFor ψ π := by
  unfold IsGeneric
  constructor
  · rintro ⟨ψ', h', h1', hg⟩
    exact (isGenericFor_iff_of_continuous hψ h1 h' h1' π).2 hg
  · intro h
    exact ⟨ψ, hψ, h1, h⟩
end GlobalTheory.LocGL
