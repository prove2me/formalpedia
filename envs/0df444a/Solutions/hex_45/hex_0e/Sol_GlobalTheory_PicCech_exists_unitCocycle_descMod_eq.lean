-- Prove2me | solution 1 for GlobalTheory.PicCech.exists_unitCocycle_descMod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:29:37.166056+00:00
-- url     : https://prove2.me/submissions/13c682b5-fcb6-4ef9-abec-2da31253e9d0

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEq
import Theorems.hex_3b.hex_da.Thm_GlobalTheory_PicCech_exists_sum_of_mem_mul
import Theorems.hex_ad.hex_e3.Thm_GlobalTheory_PicCech_sum_tmul_mul_one_tmul
import Theorems.hex_59.hex_94.Thm_GlobalTheory_PicCech_sum_tmul_mul_sum_tmul
import Theorems.hex_87.hex_31.Thm_GlobalTheory_PicCech_cocycle_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.PicCech
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], descMod A B 1 ≤ 1 →
    ∀ I : (Submodule A B)ˣ, ∃ u : (B ⊗[A] B)ˣ, UCoc A B u ∧ descMod A B u = (I : Submodule A B) := by
  intro A B _ _ _ h1 I
  have hone : (1 : B) ∈ (I : Submodule A B) * ↑I⁻¹ := by
    rw [I.mul_inv]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  obtain ⟨ι, _, x, y, hx, hy, hs⟩ := exists_sum_of_mem_mul hone
  have hxy : ∀ i j, x i * y j ∈ (1 : Submodule A B) := fun i j => by
    rw [← I.mul_inv]; exact Submodule.mul_mem_mul (hx i) (hy j)
  have hyx : ∀ i j, y i * x j ∈ (1 : Submodule A B) := fun i j => by
    rw [← I.inv_mul]; exact Submodule.mul_mem_mul (hy i) (hx j)
  have hs' : ∑ i, y i * x i = 1 := by simp_rw [mul_comm (y _)]; exact hs
  have huv := sum_tmul_mul_sum_tmul x y hs hxy
  let u : (B ⊗[A] B)ˣ := ⟨∑ i, x i ⊗ₜ[A] y i, ∑ j, y j ⊗ₜ[A] x j, huv, by rw [mul_comm]; exact huv⟩
  refine ⟨u, cocycle_sum x y hs hyx, le_antisymm ?_ ?_⟩
  · intro b hb
    have hb' : (∑ i, x i ⊗ₜ[A] y i) * ((1 : B) ⊗ₜ[A] b) = b ⊗ₜ[A] (1 : B) := hb
    have key : ∀ i, b * y i ∈ (1 : Submodule A B) := by
      intro i
      apply h1
      show ((1 : (B ⊗[A] B)ˣ) : B ⊗[A] B) * ((1 : B) ⊗ₜ[A] (b * y i)) = (b * y i) ⊗ₜ[A] (1 : B)
      have hv := sum_tmul_mul_one_tmul y x hs' (b := y i) (fun j => hxy j i)
      calc ((1 : (B ⊗[A] B)ˣ) : B ⊗[A] B) * ((1 : B) ⊗ₜ[A] (b * y i))
          = ((∑ i, x i ⊗ₜ[A] y i) * ((1 : B) ⊗ₜ[A] b)) * ((∑ j, y j ⊗ₜ[A] x j) * ((1 : B) ⊗ₜ[A] y i)) := by
            rw [mul_mul_mul_comm, huv, Algebra.TensorProduct.tmul_mul_tmul, Units.val_one, one_mul, one_mul, one_mul]
        _ = (b * y i) ⊗ₜ[A] (1 : B) := by rw [hb', hv, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hb2 : b = ∑ i, (b * y i) * x i := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hs', mul_one]
    rw [hb2]
    exact Submodule.sum_mem _ fun i _ => by simpa using Submodule.mul_mem_mul (key i) (hx i)
  · intro b hb
    exact sum_tmul_mul_one_tmul x y hs (fun i => by rw [← I.inv_mul]; exact Submodule.mul_mem_mul (hy i) hb)
end GlobalTheory.PicCech
