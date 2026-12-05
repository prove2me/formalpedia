-- Prove2me | solution 1 for GlobalTheory.IntTerm.ptMat_row_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:35.914075+00:00
-- url     : https://prove2.me/submissions/b6fb3eca-47ce-43dc-8e3d-156502f9d5d9

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_IntTerm_lo_det
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IntTerm_lo_inv
import Theorems.hex_80.hex_03.Thm_GlobalTheory_IntTerm_lo_mul
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_IntTerm_up_mul
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
theorem solution {m : ℕ} {w w' : Point E m} {l u l' u' : Matrix (Fin m) (Fin m) E} (hl : IsLo l) (hu : IsUp u)
    (hl' : IsLo l') (hu' : IsUp u') (e : l * ptMat w * u = l' * ptMat w' * u') {a c c' : Fin m}
    (h1 : ptMat w a c ≠ 0) (h2 : ∀ k, k ≠ a → ptMat w k c = 0) (h3 : ∀ b, b ≠ c' → ptMat w' a b = 0) :
    c' ≤ c ∧ (c' = c → ptMat w a c = ptMat w' a c') := by
  have e2 : l'⁻¹ * l * ptMat w = ptMat w' * (u' * u⁻¹) := by
    have := congrArg (fun W => l'⁻¹ * W * u⁻¹) e
    simp only [Matrix.mul_assoc, up_mul_inv hu, Matrix.mul_one] at this
    rwa [← Matrix.mul_assoc l'⁻¹ l', Matrix.nonsing_inv_mul l' (by simp [lo_det hl']), Matrix.one_mul,
      ← Matrix.mul_assoc] at this
  have hv := up_mul hu' (up_inv hu)
  have e3 := congrFun (congrFun e2 a) c
  rw [Matrix.mul_apply, Matrix.mul_apply (M := ptMat w'),
    Finset.sum_eq_single a (fun k _ hk => by rw [h2 k hk, mul_zero]) (by simp),
    Finset.sum_eq_single c' (fun k _ hk => by rw [h3 k hk, zero_mul]) (by simp),
    (lo_mul (lo_inv hl') hl a a).2 rfl, one_mul] at e3
  exact ⟨not_lt.1 fun h => h1 (by rw [e3, (hv _ _).1 h, mul_zero]),
    fun h => by rw [e3, (hv _ _).2 h, mul_one]⟩
