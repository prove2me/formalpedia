-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_leadingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:46:00.743234+00:00
-- url     : https://prove2.me/submissions/fc7b2dcb-9319-45e5-b5e0-ee4247edfbc0

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n k : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n)
    {j : Fin n} (hj : k ≤ j.1) {x : E}
    (hx : x ∈ hT.leadingEigenSubspace hn hk) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  let b := hT.eigenvectorBasis hn
  change inner 𝕜 (b j) x = 0
  exact Submodule.span_induction
    (p := fun y _ => inner 𝕜 (b j) y = 0)
    (s := Set.range fun i : Fin k => hT.eigenvectorBasis hn (Fin.castLE hk i))
    (fun y hy => by
      rcases hy with ⟨i, rfl⟩
      have hne : j ≠ Fin.castLE hk i := by
        intro h
        have hlt : j.1 < k := by
          simp [h, i.2]
        omega
      simpa [b] using b.inner_eq_zero hne)
    (by simp)
    (fun y z hy hz hiy hiz => by simp [inner_add_right, hiy, hiz])
    (fun a y hy hiy => by rw [inner_smul_right, hiy, mul_zero])
    (by simpa [leadingEigenSubspace] using hx)
end LinearMap.IsSymmetric
