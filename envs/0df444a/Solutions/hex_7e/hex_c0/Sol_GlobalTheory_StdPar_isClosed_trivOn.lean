-- Prove2me | solution 1 for GlobalTheory.StdPar.isClosed_trivOn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:22.412386+00:00
-- url     : https://prove2.me/submissions/3b73184f-a0a8-42db-98df-701c3d222dbb

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Theorems.hex_53.hex_9c.Thm_GlobalTheory_StdPar_continuous_mat
import Theorems.hex_31.hex_b8.Thm_GlobalTheory_StdPar_ring_facts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E) (S : Finset (Fin r))
variable {σ J X Y}
theorem solution {A B : Submodule (AF F ⊗[F] E) (Fin n → AF F ⊗[F] E)} (hA : IsClosed (A : Set (Fin n → AF F ⊗[F] E))) :
    IsClosed (trivOn σ J A B : Set (GAd σ J)) := by
  obtain ⟨_, _⟩ := ring_facts (F := F) (E := E)
  have e : ∀ (a : GAd σ J) y, (matHom _ σ J a⁻¹).1 *ᵥ (matHom _ σ J a).1 *ᵥ y = y := fun a y => by
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]
  have : (trivOn σ J A B : Set (GAd σ J)) = (⋂ y ∈ A, {g | (matHom _ σ J g).1 *ᵥ y ∈ A} ∩ {g | (matHom _ σ J g⁻¹).1 *ᵥ y ∈ A}) ∩
      ⋂ y ∈ B, {g | (matHom _ σ J g).1 *ᵥ y - y ∈ A} := Set.ext fun g => by
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun y hy => ⟨(h.1 y).1 hy, ((inv_mem h).1 y).1 hy⟩, h.2⟩,
      fun h => ⟨fun y => ⟨fun hy => (h.1 y hy).1, fun hy => e g y ▸ (h.1 _ hy).2⟩, h.2⟩⟩
  rw [this]
  exact (isClosed_biInter fun y _ => (hA.preimage (continuous_mat.matrix_mulVec continuous_const)).inter
    (hA.preimage ((continuous_mat.comp continuous_inv).matrix_mulVec continuous_const))).inter
    (isClosed_biInter fun y _ => hA.preimage ((continuous_mat.matrix_mulVec continuous_const).sub continuous_const))
