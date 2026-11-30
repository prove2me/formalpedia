-- Prove2me | solution 1 for GlobalTheory.Avoid.exists_basis_map_one_tmul_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T17:26:08.768497+00:00
-- url     : https://prove2.me/submissions/91173319-47db-4be7-b42a-e6d0b2745045

import Mathlib
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Function
open scoped TensorProduct Pointwise
open GlobalTheory
open GlobalTheory.Avoid
open Module Function
open scoped TensorProduct Pointwise
namespace GlobalTheory.Avoid
namespace _root_.GlobalTheory.Avoid
theorem _root_.solution {K L V W ι : Type*} [CommRing K] [Field L]
    [Algebra K L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    [Module.Finite L W] {d : ℕ} (hd : finrank L W = d) (G : L ⊗[K] V →ₗ[L] W)
    (hG : Surjective G) (v : ι → V) (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (σ : Fin d → ι) (b : Basis (Fin d) L W), Injective σ ∧ ∀ k, b k = G (1 ⊗ₜ v (σ k)) := by
  classical
  have hspanT : Submodule.span L (Set.range fun i => (1 : L) ⊗ₜ[K] v i) = ⊤ := by
    rw [eq_top_iff]
    rintro t -
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul l y =>
      have hy : y ∈ Submodule.span K (Set.range v) := hv ▸ Submodule.mem_top
      have h1 : TensorProduct.mk K L V 1 y ∈
          Submodule.span K (TensorProduct.mk K L V 1 '' Set.range v) :=
        Submodule.apply_mem_span_image_of_mem_span _ hy
      have h2 := Submodule.span_le_restrictScalars K L _ h1
      rw [← Set.range_comp] at h2
      have h3 : l ⊗ₜ[K] y = l • ((1 : L) ⊗ₜ[K] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h3]
      exact Submodule.smul_mem _ l h2
    | add a b ha hb => exact add_mem ha hb
  have hw : Submodule.span L (Set.range fun i => G ((1 : L) ⊗ₜ[K] v i)) = ⊤ := by
    have h : (Set.range fun i => G ((1 : L) ⊗ₜ[K] v i)) =
        G '' Set.range fun i => (1 : L) ⊗ₜ[K] v i := by
      rw [← Set.range_comp]; rfl
    rw [h, Submodule.span_image, hspanT, Submodule.map_top, LinearMap.range_eq_top.mpr hG]
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' L fun i => G ((1 : L) ⊗ₜ[K] v i)
  let b := Basis.mk hli (hspan.trans hw).ge
  haveI : Finite κ := Module.Finite.finite_basis b
  haveI := Fintype.ofFinite κ
  have hcard : Fintype.card κ = d := by rw [← hd, Module.finrank_eq_card_basis b]
  let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, b.reindex e.symm, ha.comp e.injective, fun k => ?_⟩
  simp [b, Basis.mk_apply]
end _root_.GlobalTheory.Avoid
end GlobalTheory.Avoid
