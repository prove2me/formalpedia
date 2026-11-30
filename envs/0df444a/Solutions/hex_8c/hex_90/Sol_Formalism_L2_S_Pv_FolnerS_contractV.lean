-- Prove2me | solution 1 for Formalism.L2.S.Pv.FolnerS.contractV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:20.33013+00:00
-- url     : https://prove2.me/submissions/d2ba123d-46e2-4be8-ad75-94747c1c0143

import Mathlib
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
import Definitions.hex_66.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_ModBase
import Definitions.hex_bd.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnipotentRadicalContracting
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_cb.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_IsClosedS
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_54.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerS2
import Theorems.hex_2f.hex_25.Thm_Formalism_L2_S_Pv_FolnerS_isCompact_Cg
import Theorems.hex_fe.hex_a9.Thm_Formalism_L2_S_Pv_FolnerS_toM_cjB_aT
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_93.hex_5e.Thm_Formalism_L2_S_Pv_FolnerAbs_cjB_mul
import Theorems.hex_e8.hex_48.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_val
import Theorems.hex_af.hex_2f.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_isClosedEmbedding_val
import Theorems.hex_9a.hex_ff.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_dS_conj_UW
import Theorems.hex_12.hex_c8.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_dS_inv_eq
import Theorems.hex_1f.hex_89.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_norm_dS_conj_le
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerS
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW PI.QuotSetU.UnitaryGroupMassFormula.ModW PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG
  Formalism.L2.S.Pv.FolnerAbs Formalism.L2.SG.Pf.EnergyAbs
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.S.Pv.FolnerS
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (K : Set (GH k r)) (hK : IsCompact K) (hKS : K ⊆ Sg k r z)
    (V : Set (GH k r)) (hV : V ∈ 𝓝 (1 : GH k r)) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, cjB (aT k r ^ m) x ∈ Cg k r z * V := by
  have hC := isCompact_Cg (k := k) (r := r) hz hT
  have hI := (isClosedEmbedding_val (hG := unitary_hermitian_group k r)).isInducing
  rw [hI.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨t, ht, htV⟩ := hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
  set L := (fun p : GH k r × GH k r => p.1⁻¹ * p.2) '' (Cg k r z ×ˢ K) with hLdef
  have hL : IsCompact L := (hC.prod hK).image (continuous_fst.inv.mul continuous_snd)
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (continuous_val (hG := unitary_hermitian_group k r)).continuousOn
  have hlim : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * B) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const B
    rwa [zero_mul] at this
  filter_upwards [hlim.eventually (eventually_lt_nhds hδ)] with m hm
  intro x hx
  obtain ⟨h, hh, n, hn, hxn⟩ := (hKS hx : x.toM ∈ Sset k r z)
  set c : GH k r := mk (unitary_hermitian_group k r) h hh.1 with hcdef
  have hcC : c ∈ Cg k r z := by show c.toM ∈ UWset k r z; rw [hcdef, toM_mk]; exact hh
  set ν : GH k r := c⁻¹ * x with hνdef
  have hνL : ν ∈ L := ⟨(c, x), ⟨hcC, hx⟩, rfl⟩
  have hdet : IsUnit h.det := by
    have := det_ne_zero c; rw [hcdef, toM_mk] at this; exact isUnit_iff_ne_zero.2 this
  have hνN : ν.toM = n := by
    rw [hνdef, toM_mul, toM_inv, hcdef, toM_mk, hxn, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hxe : x = c * ν := by rw [hνdef, mul_inv_cancel_left]
  have hs0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hs1 : ((1 / 2 : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcfix : cjB (aT k r ^ m) c = c := by
    ext1
    rw [toM_cjB_aT, dS_inv_eq hs0.ne', hcdef, toM_mk]
    exact dS_conj_UW hs0.ne' hh
  rw [hxe, cjB_mul, hcfix]
  refine Set.mul_mem_mul hcC (htV (hball ?_))
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro i
  rw [dist_pi_lt_iff hδ]
  intro j
  show dist ((cjB (aT k r ^ m) ν).toM i j) ((1 : GH k r).toM i j) < δ
  rw [toM_one, dist_eq_norm, ← Matrix.sub_apply, toM_cjB_aT, hνN]
  have hbd : ‖n i j‖ ≤ B := by
    rw [← hνN]
    exact le_trans (le_trans (norm_le_pi_norm (ν.val i) j) (norm_le_pi_norm ν.val i)) (hB ν hνL)
  calc ‖(dS k r ((1 / 2 : ℝ) ^ m) * n * (dS k r ((1 / 2 : ℝ) ^ m))⁻¹ - 1) i j‖
      ≤ (1 / 2 : ℝ) ^ m * ‖n i j‖ := norm_dS_conj_le hs0 hs1 hn i j
    _ ≤ (1 / 2 : ℝ) ^ m * B := mul_le_mul_of_nonneg_left hbd hs0.le
    _ < δ := hm
end Formalism.L2.S.Pv.FolnerS
