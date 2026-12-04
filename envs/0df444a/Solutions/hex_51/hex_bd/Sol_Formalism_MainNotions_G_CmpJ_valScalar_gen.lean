-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.valScalar_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:33:59.32659+00:00
-- url     : https://prove2.me/submissions/76a95ce9-c93f-42f9-8646-b6f434478b18

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_07.hex_4a.Thm_Formalism_MainNotions_G_CmpJ_val_ne_zero
import Theorems.hex_56.hex_8c.Thm_Formalism_MainNotions_G_CmpJ_val_inv
import Theorems.hex_9e.hex_4d.Thm_Formalism_MainNotions_G_CmpJ_val_pow
import Theorems.hex_e5.hex_d1.Thm_Formalism_MainNotions_G_CmpJ_val_zpow
import Theorems.hex_8e.hex_d5.Thm_Formalism_MainNotions_G_CmpJ_unit_of_val_zero
import Theorems.hex_21.hex_0d.Thm_Formalism_MainNotions_G_CmpJ_algebraMap_unit_zpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL O Kf : Type} [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (hinj : Function.Injective (algebraMap O Kf)) (e : LL →+* Kf) (val : AddValuation LL (WithTop ℤ))
    (hint : ∀ x, (0 : WithTop ℤ) ≤ val x ↔ e x ∈ Set.range (algebraMap O Kf)) (p E : ℕ) (hE : 0 < E)
    (hp : val (p : LL) = (((E : ℕ) : ℤ) : WithTop ℤ)) (a : LL) (n : ℤ) (han : val a = (n : WithTop ℤ)) (s : ℝ) (ϖ : O)
    (hϖ : Irreducible ϖ) (o : O)
    (ho : e a = algebraMap O Kf ϖ ^ ⌈s * ((addVal O (p : O)).toNat : ℝ)⌉ * algebraMap O Kf o) : (E : ℝ) * s ≤ (n : ℝ) := by
  have hp0 : (p : LL) ≠ 0 := val_ne_zero val hp
  have hPO : algebraMap O Kf (p : O) = e (p : LL) := by rw [map_natCast, map_natCast]
  have hP0 : (p : O) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPO
    exact hp0 ((map_eq_zero e).1 hPO.symm)
  obtain ⟨U, η, hη⟩ := eq_unit_mul_pow_irreducible hP0 hϖ
  have hU : (addVal O (p : O)).toNat = U := by
    rw [hη, addVal_def' η hϖ U]
    rfl
  rw [hU] at ho
  have hU1 : 1 ≤ U := by
    by_contra hU0
    have hU0' : U = 0 := by omega
    rw [hU0', pow_zero, mul_one] at hη
    have h1 : e ((p : LL)⁻¹) ∈ Set.range (algebraMap O Kf) := by
      refine ⟨((η⁻¹ : Oˣ) : O), ?_⟩
      rw [map_inv₀, ← hPO, hη]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 := (hint _).2 h1
    rw [val_inv val hp] at h2
    have h3 : (0 : ℤ) ≤ -((E : ℕ) : ℤ) := by exact_mod_cast h2
    omega
  by_contra hlt
  rw [not_le] at hlt
  have hk : s * (U : ℝ) ≤ (⌈s * (U : ℝ)⌉ : ℝ) := Int.le_ceil _
  generalize ⌈s * (U : ℝ)⌉ = k at ho hk
  have hd : (U : ℤ) * n + 1 ≤ k * (E : ℤ) := by
    have hUr : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
    have hEr : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
    have h1 : (U : ℝ) * (n : ℝ) < (k : ℝ) * (E : ℝ) := by
      calc (U : ℝ) * (n : ℝ) < (U : ℝ) * ((E : ℝ) * s) := mul_lt_mul_of_pos_left hlt hUr
        _ = (s * (U : ℝ)) * (E : ℝ) := by ring
        _ ≤ (k : ℝ) * (E : ℝ) := mul_le_mul_of_nonneg_right hk hEr.le
    have h2 : (U : ℤ) * n < k * (E : ℤ) := by exact_mod_cast h1
    omega
  have hu : val (a ^ E * (p : LL) ^ (-n)) = ((0 : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, val_pow val han E, val_zpow val hp (-n), ← WithTop.coe_add]
    congr 1
    ring
  obtain ⟨ζ, hζ⟩ := unit_of_val_zero hinj e val hint hu
  have hϖK : algebraMap O Kf ϖ ≠ 0 := fun h0 => hϖ.ne_zero (hinj (by rw [h0, map_zero]))
  have hηK : algebraMap O Kf (η : O) ≠ 0 := fun h0 => η.ne_zero (hinj (by rw [h0, map_zero]))
  obtain ⟨d, hdd⟩ : ∃ d : ℕ, k * (E : ℤ) + -((U : ℤ) * n) = ((d + 1 : ℕ) : ℤ) :=
    ⟨(k * (E : ℤ) - (U : ℤ) * n - 1).toNat, by push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  have h1 : algebraMap O Kf (ζ : O) = algebraMap O Kf ϖ ^ (k * (E : ℤ)) * algebraMap O Kf o ^ E *
      ((algebraMap O Kf (η : O)) ^ (-n) * algebraMap O Kf ϖ ^ (-((U : ℤ) * n))) := by
    rw [← hζ, map_mul, map_pow, map_zpow₀, ho, ← hPO, hη, map_mul, map_pow, mul_pow, mul_zpow, ← zpow_natCast,
      ← zpow_mul, ← zpow_natCast (algebraMap O Kf ϖ) U, ← zpow_mul, mul_neg]
  have hA : (algebraMap O Kf (η : O)) ^ (-n) * (algebraMap O Kf (η : O)) ^ n = 1 := by
    rw [← zpow_add₀ hηK, neg_add_cancel, zpow_zero]
  have hB : algebraMap O Kf ϖ ^ (k * (E : ℤ)) * algebraMap O Kf ϖ ^ (-((U : ℤ) * n)) = algebraMap O Kf ϖ ^ (d + 1) := by
    rw [← zpow_add₀ hϖK, hdd, zpow_natCast]
  have h2 : algebraMap O Kf (ζ : O) * (algebraMap O Kf (η : O)) ^ n = algebraMap O Kf ϖ ^ (d + 1) * algebraMap O Kf o ^ E := by
    calc algebraMap O Kf (ζ : O) * (algebraMap O Kf (η : O)) ^ n
        = (algebraMap O Kf ϖ ^ (k * (E : ℤ)) * algebraMap O Kf ϖ ^ (-((U : ℤ) * n))) * algebraMap O Kf o ^ E *
            ((algebraMap O Kf (η : O)) ^ (-n) * (algebraMap O Kf (η : O)) ^ n) := by rw [h1]; ring
      _ = _ := by rw [hA, hB, mul_one]
  have h3 : ((ζ * η ^ n : Oˣ) : O) = ϖ * (ϖ ^ d * o ^ E) := by
    apply hinj
    rw [Units.val_mul, map_mul, algebraMap_unit_zpow, h2, map_mul, map_mul, map_pow, map_pow, pow_succ]
    ring
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (h3 ▸ (ζ * η ^ n).isUnit))
end Formalism.MainNotions.G.CmpJ
