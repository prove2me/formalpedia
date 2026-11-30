-- Prove2me | solution 1 for GlobalTheory.RightInvCompl.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:36:23.745534+00:00
-- url     : https://prove2.me/submissions/2d31833c-208c-48b0-990f-3ae3bf028c4f

import Mathlib
import Definitions.hex_50.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.RightInvCompl
namespace GlobalTheory.RightInvCompl
theorem _root_.solution {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f f' : V →ₗ[K] W) (s s' : W →ₗ[K] V) (h : ∀ w, f (s w) = w) (h' : ∀ w, f' (s' w) = w) :
    ∃ e : V ≃ₗ[K] V, ∀ v, f (e v) = f' v := by
  have r : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 (fun w => ⟨_, h w⟩)
  have r' : LinearMap.range f' = ⊤ := LinearMap.range_eq_top.2 (fun w => ⟨_, h' w⟩)
  have a := LinearMap.finrank_range_add_finrank_ker f
  have a' := LinearMap.finrank_range_add_finrank_ker f'
  rw [r] at a
  rw [r'] at a'
  have hk : Module.finrank K (LinearMap.ker f') = Module.finrank K (LinearMap.ker f) := by omega
  let k := LinearEquiv.ofFinrankEq _ _ hk
  refine ⟨(splitEquiv f' s' h').trans ((k.prodCongr (LinearEquiv.refl K W)).trans
    (splitEquiv f s h).symm), fun v => ?_⟩
  have hz : ∀ x : LinearMap.ker f, f x.1 = 0 := fun x => x.2
  show f ((k _).1 + s (f' v)) = f' v
  rw [map_add, hz, h, zero_add]
end GlobalTheory.RightInvCompl
