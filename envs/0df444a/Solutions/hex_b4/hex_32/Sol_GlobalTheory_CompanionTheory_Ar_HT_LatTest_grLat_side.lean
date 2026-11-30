-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLat_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:04:49.39373+00:00
-- url     : https://prove2.me/submissions/a6c3a18b-1e15-4ba9-9235-76c2a4cfa7e3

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
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (b : Basis (Fin 2) C V) :
    grLat (Submodule.span O {b 0 + b 1}) b 0 = ⊥ ∧
      grLat (Submodule.span O {b 0 + b 1}) b 1 = Submodule.span O {(1 : C)} := by
  constructor
  · rw [eq_bot_iff]
    rintro _ ⟨x, ⟨hx, hF⟩, rfl⟩
    obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h1 := b.flag_le_ker_coord (k := (0 : Fin 2).succ) (l := 1) (by decide) hF
    rw [LinearMap.mem_ker, LinearMap.map_smul_of_tower] at h1
    have h2 : o • (1 : C) = 0 := by simpa using h1
    change b.coord 0 _ ∈ _
    rw [LinearMap.map_smul_of_tower]
    simpa using h2
  · apply le_antisymm
    · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
      obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hx
      change b.coord 1 _ ∈ _
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ o (by simp)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨b 0 + b 1, ⟨Submodule.mem_span_singleton_self _, ?_⟩, by simp⟩
      exact Submodule.add_mem (b.flag (1 : Fin 2).succ) (b.self_mem_flag (by decide))
        (b.self_mem_flag (by decide))
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
