-- Prove2me | solution 1 for GlobalTheory.NormDl.exists_inv_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:58.992251+00:00
-- url     : https://prove2.me/submissions/320ec1db-1d8a-46d8-b2d8-1eb9aa4b43d4

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_ae.hex_da.Thm_GlobalTheory_NormDl_prim_subHom
import Theorems.hex_32.hex_76.Thm_GlobalTheory_NormDl_prim_prod
import Theorems.hex_5c.hex_48.Thm_GlobalTheory_NormDl_modularTowerExp_slAction_T_pow
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_ThAdd_Dv_mul
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_ThAdd_Ig_mul
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_ThAdd_dv_iff
import Theorems.hex_28.hex_0d.Thm_GlobalTheory_ThAdd_prim_mul
import Theorems.hex_d7.hex_e0.Thm_GlobalTheory_ThAdd_theta_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution (X : Tower Ω ε) (A : ValuationSubring Ω) (l n : ℕ) (f : X.K) (φ : HahnSeries ℚ Ω)
    (hf : X.sl (ofSL ModularGroup.T) f = f) (h : IsDl X A l n 1 f φ) :
    ∃ (a b : X.K) (κ : Ω), κ ≠ 0 ∧ f * b = algebraMap Ω X.K κ * a ∧ Prim A (X.exp a) ∧ Prim A (X.exp b) ∧
      X.sl (ofSL ModularGroup.T) a = a ∧ X.sl (ofSL ModularGroup.T) b = b ∧
      Dv A l n (φ * X.exp a * X.exp b - (theta 1 (X.exp a) * X.exp b - X.exp a * theta 1 (X.exp b))) := by
  obtain ⟨-, a, b, κ, hκ, e, pa, pb, c⟩ := h
  rw [dv_iff] at c
  obtain ⟨M, hM, hb⟩ := X.level b
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hT : X.sl (ofSL (ModularGroup.T ^ (m + 1))) b = b := by
    apply hb
    rw [CongruenceSubgroup.Gamma_mem]
    have := ModularGroup.coe_T_zpow ((m + 1 : ℕ) : ℤ)
    rw [zpow_natCast] at this
    have h' : ∀ i j, (ModularGroup.T ^ (m + 1)) i j =
      (!![1, ((m + 1 : ℕ) : ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j => by rw [← this]
    simp only [h']
    simp [-Nat.cast_add, -Nat.cast_succ]
  set Q := ∏ k ∈ Finset.range m, X.sl (ofSL (ModularGroup.T ^ (k + 1))) b with hQ
  have pQ : Prim A (X.exp Q) := by
    rw [hQ, map_prod]
    exact prim_prod _ fun k => by rw [modularTowerExp_slAction_T_pow]; exact prim_subHom ε _ 1 pb
  have tb : X.sl (ofSL ModularGroup.T) (b * Q) = b * Q := by
    have h1 : b * Q = ∏ k ∈ Finset.range (m + 1), X.sl (ofSL (ModularGroup.T ^ k)) b := by
      rw [Finset.prod_range_succ', pow_zero, map_one, X.sl_one, mul_comm]
    conv_lhs => rw [h1, map_prod]
    simp only [← X.sl_mul, ← map_mul, ← pow_succ]
    rw [Finset.prod_range_succ, hT, mul_comm]
  have e' : f * (b * Q) = algebraMap Ω X.K κ * (a * Q) := by rw [← mul_assoc, e, mul_assoc]
  refine ⟨a * Q, b * Q, κ, hκ, e', by rw [map_mul]; exact prim_mul pa pQ, by rw [map_mul]; exact prim_mul pb pQ,
    ?_, tb, ?_⟩
  · have := congrArg (X.sl (ofSL ModularGroup.T)) e'
    rw [map_mul, hf, tb, e', map_mul (X.sl _) (algebraMap Ω X.K κ), AlgEquiv.commutes] at this
    exact (mul_left_cancel₀ ((map_ne_zero _).2 hκ) this).symm
  · convert c.mul (Ig.mul pQ.1 pQ.1) using 1
    simp only [map_mul, theta_mul]; ring
end GlobalTheory.NormDl
