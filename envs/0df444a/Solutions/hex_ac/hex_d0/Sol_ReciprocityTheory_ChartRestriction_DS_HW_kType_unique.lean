-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.kType_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:38:13.191057+00:00
-- url     : https://prove2.me/submissions/a1ef879f-2431-432e-95fd-b86e6ec8f6b1

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Theorems.hex_e0.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_offdiag_zero
import Theorems.hex_50.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kHighest
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_67.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kSpan_eq_top
import Theorems.hex_be.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kUnit
import Theorems.hex_ca.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_op_curve
import Theorems.hex_23.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_exists_curve
import Theorems.hex_f9.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_HW_exists_log
import Theorems.hex_69.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_exists_isometry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T T' : KType ε Λ) :
    ∃ φ : T.V ≃ₗᵢ[ℂ] T'.V, (∀ (k : KG ε) (v : T.V), φ (T.op k v) = T'.op k (φ v)) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, X * Jm ε = Jm ε * X → ∀ v : T.V, φ (T.dτ X v) = T'.dτ X (φ v)) ∧
      φ T.w = T'.w := by
  obtain ⟨φ, hφF, hφw⟩ := uq_exists_isometry ε (kunits T) (kunits T') Λ T.w T'.w (KType.kRel T)
    (KType.kRel T') (KType.kUnit T) (KType.kUnit T') (uq_kHighest T) (uq_kHighest T') T.w_norm
    T'.w_norm (KType.kSpan_eq_top T) (KType.kSpan_eq_top T')
  have expand : ∀ (S : KType ε Λ) (X : Matrix (Fin n) (Fin n) ℂ) (u : S.V),
      S.dτ X u = ∑ a, ∑ b, X a b • S.dτ (Matrix.single a b 1) u := by
    intro S X u
    have hs : ∀ i j, Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := fun i j => by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [hs, map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have hdτ : ∀ X : Matrix (Fin n) (Fin n) ℂ, X * Jm ε = Jm ε * X → ∀ v : T.V,
      φ (T.dτ X v) = T'.dτ X (φ v) := by
    intro X hX v
    rw [expand T X v, expand T' X (φ v), map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : ε a = ε b
    · rw [map_smul]
      congr 1
      exact hφF a b h v
    · rw [uq_offdiag_zero hX h, zero_smul, zero_smul, map_zero]
  refine ⟨φ, ?_, hdτ, hφw⟩
  intro k v
  obtain ⟨Y, hY, hkY⟩ := exists_log ε k
  obtain ⟨γ, hγ⟩ := exists_curve ε hY
  have h1 : toMK (γ 1) = toMK k := by
    rw [hγ 1, hkY]
    simp
  have hk : γ 1 = k := Subtype.ext (Subtype.ext (Units.ext h1))
  have hop : ∀ S : KType ε Λ, S.op k = NormedSpace.exp (S.dτ Y) := by
    intro S
    rw [← hk, KType.op_curve S hY γ hγ 1]
    simp
  rw [hop T, hop T']
  let f := φ.toContinuousLinearEquiv.conjContinuousAlgEquiv
  have hf : f (T.dτ Y) = T'.dτ Y := by
    ext u
    simp only [f, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, hdτ Y hY.2]
    simp
  letI : NormedAlgebra ℚ (T.V →L[ℂ] T.V) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (T'.V →L[ℂ] T'.V) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hexp := NormedSpace.map_exp f (map_continuous f) (T.dτ Y)
  rw [hf] at hexp
  rw [← hexp]
  simp [f, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
end ReciprocityTheory.ChartRestriction.DS.HW
