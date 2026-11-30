-- Prove2me | solution 1 for GlobalTheory.IotaDet.eigen_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:57:01.093779+00:00
-- url     : https://prove2.me/submissions/880a9276-4615-4f95-bc67-3808602b03f4

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_b0.hex_d7.Thm_GlobalTheory_IotaDet_aeval_eigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution {R C Λ : Type} [CommRing R] [Field C] [Algebra R C] [CommRing Λ] [Algebra R Λ]
    {h : ℕ} (hinj : Function.Injective (algebraMap R C)) (a : Λ)
    (ha : ∀ b : Λ, ∃ m : R, m ≠ 0 ∧ ∃ Q : Polynomial R, m • b = Polynomial.aeval a Q)
    (ρ : Λ →ₐ[R] Matrix (Fin h) (Fin h) C) (t : Λ →ₐ[R] C) (u : Fin h → C)
    (hu : Matrix.toLin' (ρ a) u = t a • u) (b : Λ) : Matrix.toLin' (ρ b) u = t b • u := by
  obtain ⟨m, hm, Q, hQ⟩ := ha b
  have hm' : algebraMap R C m ≠ 0 := fun h0 => hm (hinj (by rw [h0, map_zero]))
  have e := aeval_eigen (ρ a) (t a) u hu Q
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← hQ, map_smul ρ,
    map_smul t, ← algebraMap_smul C m (ρ b), map_smul, LinearMap.smul_apply, Algebra.smul_def m (t b),
    ← smul_smul] at e
  exact smul_right_injective _ hm' e
end GlobalTheory.IotaDet
