-- Prove2me | solution 1 for GlobalTheory.KummerAlg.smul_top_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:31:36.615469+00:00
-- url     : https://prove2.me/submissions/13fcc7d9-67a6-45aa-a8c9-cc17a68a5bb2

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerAlg
open MvPolynomial
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {q : ℕ}
namespace GlobalTheory.KummerAlg
theorem _root_.solution [Module.Invertible B L]
    (φ : MultilinearMap B (fun _ : Fin (q + 1) => L) B) (m : Ideal B) [hm : m.IsMaximal]
    (e : L) (he : φ (fun _ => e) ∉ m) : m • (⊤ : Submodule B (Alg φ)) ≠ ⊤ := by
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  let K := AlgebraicClosure (B ⧸ m)
  have hK : ∀ b : B, algebraMap B K b = algebraMap (B ⧸ m) K (Ideal.Quotient.mk m b) := fun b =>
    IsScalarTower.algebraMap_apply B (B ⧸ m) K b
  have hu : IsUnit (algebraMap B K (φ (fun _ => e))) := by
    rw [hK, isUnit_iff_ne_zero, ne_eq, map_eq_zero_iff _ (algebraMap (B ⧸ m) K).injective,
      Ideal.Quotient.eq_zero_iff_mem]
    exact he
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap B K (φ (fun _ => e)))
    (Nat.succ_pos q)
  let g := liftRoot φ e hu x hx
  intro htop
  have hle : m • (⊤ : Submodule B (Alg φ)) ≤ Submodule.comap g.toLinearMap ⊥ := by
    refine Submodule.smul_le.2 fun r hr n _ => ?_
    rw [Submodule.mem_comap, Submodule.mem_bot, AlgHom.toLinearMap_apply, map_smul,
      Algebra.smul_def, hK, (Ideal.Quotient.eq_zero_iff_mem).2 hr, map_zero, zero_mul]
  have h1 : (1 : Alg φ) ∈ Submodule.comap g.toLinearMap ⊥ := hle (by rw [htop]; exact Submodule.mem_top)
  simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one, Submodule.mem_bot] at h1
  exact one_ne_zero h1
end GlobalTheory.KummerAlg
