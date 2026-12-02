-- Prove2me | solution 1 for GlobalTheory.norm_thAn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:37.248759+00:00
-- url     : https://prove2.me/submissions/a7afee47-99ca-489a-af67-035a76c9ce0b

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_64.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormSqPullbackTensorEqProd
import Theorems.hex_19.hex_7c.Thm_GlobalTheory_ThetaBound_l2_pos_of_mem_sec_of_ne_zero
import Theorems.hex_b9.hex_1b.Thm_GlobalTheory_ThetaBound_norm_polyDeriv_pullback_tensor_le
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ}
    {X : ReciprocityTheory.ChartRestriction.G.FD.Data E r} {x : ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (A : TorusAt X x)
    (q n : ℕ) (π : Vsp A.T.dim →ₗ[ℂ] Vsp A.T.dim) (hπ : IsPi A.T q π)
    (b : Fin n → Vsp A.T.dim) (P : MvPolynomial (Letter n A.T.dim) ℂ) (a : ℕ)
    (hP : P.IsHomogeneous a) (lam : ℝ) (hlam : 0 < lam)
    (hmin : ∀ γ ∈ A.T.L, γ ≠ 0 → lam ≤ ‖γ‖) :
    ‖thAn A q n π b P‖ ≤
      (∑ m ∈ P.support, ‖P.coeff m‖) * (q * Real.pi * Real.exp 1 * a) ^ ((a : ℝ) / 2) *
        (Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * Fintype.card (Idx A.T.dim)) /
          (Real.sqrt Real.pi * lam)) ^ Fintype.card (Idx A.T.dim)) ^ n := by
  have hpos : 0 < Real.sqrt (A.T.l2 1 A.s) :=
    Real.sqrt_pos.mpr (ThetaBound.l2_pos_of_mem_sec_of_ne_zero A.T le_rfl A.s_mem A.s_ne)
  rw [thAn, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_le_iff₀ (pow_pos hpos n)]
  exact ThetaBound.norm_polyDeriv_pullback_tensor_le A.T hπ.2.2.1 A.s_mem hlam hmin P a hP b
end GlobalTheory
