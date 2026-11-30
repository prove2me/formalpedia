-- Prove2me | solution 1 for Formalism.EigenvalueLevelCeiling.local_conditions_global_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:46.536162+00:00
-- url     : https://prove2.me/submissions/cfffdf8d-f45b-4044-b258-fc8267c4dccb

import Definitions.hex_37.hex_c1.Def_Formalism_MirabolicMackeyTheory_LocalConditionsWeighted
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_45.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_GlobalBoundRefinements
import Theorems.hex_3c.hex_88.Thm_Formalism_EigenvalueLevelCeiling_twist_set_double
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3c.hex_a5.Thm_Formalism_EigenvalueLevelCeiling_local_conditions_global_form
import Theorems.hex_60.hex_f7.Thm_Formalism_EigenvalueLevelCeiling_ramBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues
namespace Formalism.EigenvalueLevelCeiling
theorem _root_.solution : OnExportSet := by
  classical
  intro K _ _ _ D hD Tup μ J _ d hd M T θ S e0 r0 ε0 F0 errl Jx vU0 gq dK EA Rb EJ δq E3 hδ h1 h2 hsh hv
    hdep htw0 hEA hRb hEJ hE3
  have hR : RamBasic := ramBasic
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have htw : ∀ w ∈ S, ∑ j, (ε0 w j + ε0 (conjPl w) j) ≤ 2 / (plc w : ℝ) ^ 2 :=
    fun w hw => twist_set_double K J ε0 w (by convert htw0 w hw)
  obtain ⟨c1, c2, c3⟩ := local_conditions_global_form K D hD Tup μ J d hd M T θ S e0 r0 ε0 F0 errl Jx vU0 gq dK EA Rb EJ δq E3
    hδ h1 h2 hsh hv hdep htw hEA hRb hEJ hE3
  refine ⟨?_, c1, c2, c3⟩
  intro w hw
  obtain ⟨hp, hr1, hpc, hrc, hell⟩ := hR K w
  have hρ : (1 : ℝ) ≤ (ramw w : ℝ) := by exact_mod_cast hr1
  obtain ⟨hv0, hvc, hvg⟩ := hv w hw
  have key : ∀ j, ((idx w (M j) (matLat (θ j (μ w)) (T j (μ w))) : ℝ) +
        (idx (conjPl w) (M j) (matLat (θ j (μ w)) (T j (μ w))) : ℝ)) ≤
      (2 * ((ramw w : ℝ) * F0 w j) +
          (ramw w : ℝ) * (errl w j + (r0 w j + r0 (conjPl w) j) / (δq * (D : ℝ)))) * D +
        (ramw w : ℝ) * (ε0 w j + ε0 (conjPl w) j) := by
    intro j
    have a1 := h1 w hw j
    have a2 := h2 w hw j
    rw [hrc, hvc] at a2
    have hdj : (d j : ℝ) = D := by exact_mod_cast hd j
    rw [hdj] at a1 a2
    have a3 := hdep w hw j
    have a4 := hsh j
    have e1 : (r0 w j + dK j * vU0 w) / δq = r0 w j / δq + dK j / δq * vU0 w := by
      field_simp
    have e2 : (r0 (conjPl w) j + dK j * vU0 w) / δq = r0 (conjPl w) j / δq + dK j / δq * vU0 w := by
      field_simp
    have e3 : (r0 w j + r0 (conjPl w) j) / (δq * (D : ℝ)) * D = r0 w j / δq + r0 (conjPl w) j / δq := by
      field_simp
    rw [e1] at a1
    rw [e2] at a2
    have b1 : dK j / δq * vU0 w ≤ 3 * (D : ℝ) * vU0 w := mul_le_mul_of_nonneg_right a4 hv0
    have b2 : (e0 w j + e0 (conjPl w) j + 8 * vU0 w) * (D : ℝ) ≤ (2 * F0 w j + errl w j) * D :=
      mul_le_mul_of_nonneg_right (by linarith) hDr.le
    have b3 : ((e0 w j + vU0 w) * (D : ℝ) + (r0 w j / δq + dK j / δq * vU0 w) + ε0 w j) +
        ((e0 (conjPl w) j + vU0 w) * (D : ℝ) + (r0 (conjPl w) j / δq + dK j / δq * vU0 w) +
          ε0 (conjPl w) j) ≤
        (2 * F0 w j + errl w j) * D + (r0 w j + r0 (conjPl w) j) / (δq * (D : ℝ)) * D +
          (ε0 w j + ε0 (conjPl w) j) := by
      rw [e3]; nlinarith
    have b4 := mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ (ramw w : ℝ))
    calc _ ≤ _ := add_le_add a1 a2
      _ = (ramw w : ℝ) * (((e0 w j + vU0 w) * (D : ℝ) + (r0 w j / δq + dK j / δq * vU0 w) + ε0 w j) +
        ((e0 (conjPl w) j + vU0 w) * (D : ℝ) + (r0 (conjPl w) j / δq + dK j / δq * vU0 w) +
          ε0 (conjPl w) j)) := by ring
      _ ≤ _ := b4
      _ = _ := by ring
  calc _ ≤ _ := Finset.sum_le_sum (fun j _ => key j)
    _ = (∑ j, (2 * ((ramw w : ℝ) * F0 w j) +
          (ramw w : ℝ) * (errl w j + (r0 w j + r0 (conjPl w) j) / (δq * (D : ℝ))))) * D +
        (ramw w : ℝ) * ∑ j, (ε0 w j + ε0 (conjPl w) j) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by
      rw [hell]
      have c1 := mul_le_mul_of_nonneg_left (htw w hw) (by linarith : (0 : ℝ) ≤ (ramw w : ℝ))
      linarith
end Formalism.EigenvalueLevelCeiling
