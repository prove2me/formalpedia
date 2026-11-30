-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.latNorm_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:42.89978+00:00
-- url     : https://prove2.me/submissions/ce809df0-9009-42f3-a352-26ed9563578f

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (hv : v.Integers O) {g : V} (hg : g ≠ 0) (c : C) :
    latNorm v (Submodule.span O {g}) (c • g) = v c := by
  apply IsLeast.csInf_eq
  refine ⟨⟨c, rfl, g, Submodule.mem_span_singleton_self g, rfl⟩, ?_⟩
  rintro r ⟨a, rfl, y, hy, h⟩
  obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [← IsScalarTower.algebraMap_smul C o g, smul_smul] at h
  have h2 := smul_left_injective C hg h
  rw [h2, map_mul]
  exact mul_le_of_le_one_right' (hv.map_le_one o)
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
