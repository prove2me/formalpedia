-- Prove2me | solution 1 for GlobalTheory.EtaleSub.mem_of_mem_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:29:57.083309+00:00
-- url     : https://prove2.me/submissions/657d7c4d-768b-456a-ab01-720866a99549

import Mathlib
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
namespace GlobalTheory.EtaleSub
theorem _root_.solution {E R D M : Type} [CommRing E] [CommRing R] [Algebra E R]
    [Module.FaithfullyFlat E R] [AddCommGroup D]
    [Module E D] [AddCommGroup M] [Module R M] [Module.Free E D] [Module.Finite E D]
    (j : D →+ M) (hj : ∀ e x, j (e • x) = algebraMap E R e • j x)
    (hrank : Nontrivial R → Module.finrank E D = Module.finrank R M)
    (hspan : Submodule.span R (Set.range j) = ⊤)
    (N : Submodule E D) (x : D) (hx : j x ∈ Submodule.span R (j '' (N : Set D))) : x ∈ N := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · haveI := Module.subsingleton E D
    rw [Subsingleton.elim x 0]; exact N.zero_mem
  haveI : Nontrivial R := (FaithfulSMul.algebraMap_injective E R).nontrivial
  let b := Module.Free.chooseBasis E D
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun i => j (b i)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let c := basisOfTopLeSpanOfCardEqFinrank (fun i => j (b i)) hsp
    (by rw [← hrank inferInstance, Module.finrank_eq_card_chooseBasisIndex])
  have hc : ∀ i, c i = j (b i) := fun i => by simp [c]
  let F : M →ₗ[R] R ⊗[E] (D ⧸ N) := c.constr R fun i => (1 : R) ⊗ₜ N.mkQ (b i)
  have hF : ∀ x, F (j x) = (1 : R) ⊗ₜ N.mkQ x := by
    intro x
    rw [← b.sum_repr x]
    simp only [map_sum, hj, map_smul, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc, Module.Basis.constr_basis, algebraMap_smul, TensorProduct.tmul_smul]
  have hker : Submodule.span R (j '' (N : Set D)) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change F (j y) = 0
    rw [hF, show N.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy, TensorProduct.tmul_zero]
  have h1 : (1 : R) ⊗ₜ[E] N.mkQ x = 0 := (hF x).symm.trans (hker hx)
  exact (Submodule.Quotient.mk_eq_zero _).1
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff E (D ⧸ N) _).1 h1)
end GlobalTheory.EtaleSub
