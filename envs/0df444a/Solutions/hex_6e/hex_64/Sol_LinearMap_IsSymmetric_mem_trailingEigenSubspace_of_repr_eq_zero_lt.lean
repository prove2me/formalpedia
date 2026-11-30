-- Prove2me | solution 1 for LinearMap.IsSymmetric.mem_trailingEigenSubspace_of_repr_eq_zero_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:46:49.432704+00:00
-- url     : https://prove2.me/submissions/57066a24-a13f-49a5-a1b7-d094000373ee

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {S : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution
    (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hzero : ∀ j : Fin n, j.1 < i.1 → (hS.eigenvectorBasis hn).repr x j = 0) :
    x ∈ hS.trailingEigenSubspace hn i := by
  let b := hS.eigenvectorBasis hn
  have hsupp : ↑(b.toBasis.repr x).support ⊆ {j : Fin n | i.1 ≤ j.1} := by
    intro j hj
    by_contra hjlt
    have hzero' : b.toBasis.repr x j = 0 := by
      rw [b.coe_toBasis_repr_apply]
      exact hzero j (Nat.lt_of_not_ge hjlt)
    exact (Finsupp.mem_support_iff.mp hj) hzero'
  have hxspan : x ∈ Submodule.span 𝕜 (b '' {j : Fin n | i.1 ≤ j.1}) :=
    (b.toBasis.mem_span_image (s := {j : Fin n | i.1 ≤ j.1})).2 hsupp
  unfold trailingEigenSubspace
  refine (Submodule.span_mono ?_) hxspan
  rintro y ⟨j, hj, rfl⟩
  have hjrange : j ∈ Set.range (Fin.natAdd_castLEEmb (Nat.sub_le n i.1)) := by
    rw [Fin.range_natAdd_castLEEmb]
    change n - (n - i.1) ≤ j.1
    rw [Nat.sub_sub_self (Nat.le_of_lt i.2)]
    exact hj
  rcases hjrange with ⟨l, rfl⟩
  exact ⟨l, rfl⟩
end LinearMap.IsSymmetric
