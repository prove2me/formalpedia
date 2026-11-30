-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.isFreeOn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:56:00.965271+00:00
-- url     : https://prove2.me/submissions/f9a9c946-9afc-4b74-9e71-1a2635d2b82c

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
omit [Algebra A K] [IsScalarTower A K V]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution {ρ : 𝓞 E →+* Module.End K V} {X : Submodule A V} {t : Fin 0 → V}
    (h : IsFreeOn ρ X t) : Subsingleton V := by
  have h1 := h.2.1
  rw [h.2.2, Set.range_eq_empty, Submodule.span_empty] at h1
  refine subsingleton_of_forall_eq 0 fun y => ?_
  have : y ∈ (⊤ : Submodule K V) := trivial
  rw [← h1] at this
  simpa using this
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
