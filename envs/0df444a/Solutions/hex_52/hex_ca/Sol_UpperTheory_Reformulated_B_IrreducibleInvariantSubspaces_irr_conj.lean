-- Prove2me | solution 1 for UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.irr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:30:32.247142+00:00
-- url     : https://prove2.me/submissions/e3e74f9b-499c-432e-be3e-c3a5f6ed00e6

import Mathlib
import Definitions.hex_86.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleInvariantSubspaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces
theorem _root_.solution :
    ∀ {k : Type} [inst : Field k] {Γ : Type} [inst_1 : Group Γ] {n : ℕ} (r r' : Γ →* GL (Fin n) k) (g : GL (Fin n) k),
      (∀ (x : Γ), (r' : Γ → GL (Fin n) k) x = g * (r : Γ → GL (Fin n) k) x * g⁻¹) →
        UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.IsIrr r' → UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.IsIrr r := by
  intro k _ Γ _ n r r' g h hirr
  obtain ⟨hne, -, hmin⟩ := hirr
  refine ⟨hne, fun _ _ _ => Submodule.mem_top, fun W _ hW => ?_⟩
  have hgg : ∀ v : Fin n → k, (↑(g⁻¹) : Matrix (Fin n) (Fin n) k).mulVec
      ((↑g : Matrix (Fin n) (Fin n) k).mulVec v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hinv : UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.IsInv r'
      (W.comap (Matrix.mulVecLin (↑(g⁻¹) : Matrix (Fin n) (Fin n) k))) := by
    intro x v hv
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    rw [h x, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgg]
    exact hW x _ hv
  rcases hmin _ le_top hinv with h0 | h1
  · left
    rw [Submodule.eq_bot_iff] at h0 ⊢
    intro v hv
    have h2 : (↑g : Matrix (Fin n) (Fin n) k).mulVec v = 0 := by
      apply h0
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hgg]
      exact hv
    rw [← hgg v, h2, Matrix.mulVec_zero]
  · right
    rw [Submodule.eq_top_iff'] at h1 ⊢
    intro v
    have h2 := h1 ((↑g : Matrix (Fin n) (Fin n) k).mulVec v)
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, hgg] at h2
end UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces
