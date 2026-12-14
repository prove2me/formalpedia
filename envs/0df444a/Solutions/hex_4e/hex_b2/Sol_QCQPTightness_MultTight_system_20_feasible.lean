-- Prove2me | solution 1 for QCQPTightness.MultTight.system_20_feasible
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:32:34.935638+00:00
-- url     : https://prove2.me/submissions/e9ccde7e-15ad-4feb-893e-3db56cbda91d

import Mathlib
import Definitions.hex_82.hex_3b.Def_QCQPTightness_MultTight_QCQP
import Definitions.hex_9c.hex_b8.Def_QCQPTightness_MultTight_Mult
import Definitions.hex_cc.hex_f5.Def_QCQPTightness_MultTight_Kron

open QCQPTightness QCQPTightness.MultTight

open QCQP Matrix

/-- App. B, proof of Theorem 8 (arXiv:1911.09195v3, p. 35): if `k ≥ m + 1`, the system (20)
`⟨A_i x̂ + b_i, y ⊗ z⟩ = 0` (`i ∈ ⟦m⟧`), `y ∈ 𝐒^{k−1}` has a solution `y ∈ ℝ^k`. -/
theorem solution {N m : ℕ} (P : QCQP N m) {k n : ℕ} (h : k * n = N)
    (hkm : m + 1 ≤ k) (x : Fin N → ℝ) (z : Fin n → ℝ) :
    ∃ y : Fin k → ℝ, y ⬝ᵥ y = 1 ∧
      ∀ i, (P.A i *ᵥ x + P.b i) ⬝ᵥ kronVec h y z = 0 := by
  classical
  have hk_add : ∀ y1 y2 : Fin k → ℝ, kronVec h (y1 + y2) z = kronVec h y1 z + kronVec h y2 z := by
    intro y1 y2
    funext j
    simp only [kronVec, Pi.add_apply, add_mul]
  have hk_smul : ∀ (c : ℝ) (y : Fin k → ℝ), kronVec h (c • y) z = c • kronVec h y z := by
    intro c y
    funext j
    simp only [kronVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun y i => (P.A i *ᵥ x + P.b i) ⬝ᵥ kronVec h y z
      map_add' := by
        intro y1 y2
        funext i
        simp only [hk_add, dotProduct_add, Pi.add_apply]
      map_smul' := by
        intro c y
        funext i
        simp only [hk_smul, dotProduct_smul, Pi.smul_apply, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨y0, hy0, hy0ne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hpos : 0 < y0 ⬝ᵥ y0 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg _)) ?_
    intro h0
    exact hy0ne (dotProduct_self_eq_zero.mp h0.symm)
  refine ⟨(Real.sqrt (y0 ⬝ᵥ y0))⁻¹ • y0, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · intro i
    have h0 : L ((Real.sqrt (y0 ⬝ᵥ y0))⁻¹ • y0) = 0 := by
      rw [map_smul, LinearMap.mem_ker.mp hy0, smul_zero]
    exact congrFun h0 i
