-- Prove2me | solution 1 for GlobalTheory.Mem.An.psi0_le_exp_neg_sqrt_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:38:51.866898+00:00
-- url     : https://prove2.me/submissions/c098cf86-b3de-4670-bb35-b3aeb276ee9f

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_a5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormula
import Definitions.hex_72.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBound
import Theorems.hex_09.hex_2d.Thm_GlobalTheory_Mem_An_PsiFix_norm_psi0_le
import Theorems.hex_ec.hex_fa.Thm_GlobalTheory_Mem_An_PsiFix_large
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
namespace GlobalTheory.Mem.An
theorem _root_.solution : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne →
    GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∃ C c : ℝ, 0 < c ∧ ∀ u : ℝ, 2 ≤ u →
      ‖GlobalTheoryTheory.psi0 χ u‖ ≤ C * u * Real.exp (-c * Real.sqrt (Real.log u)) := by
  intro h1 h2 h3 h4 hZ q _ χ hχ
  obtain ⟨K, c, hK, hc, hl⟩ := PsiFix.large h1 h2 h3 h4 hZ q χ hχ
  set S := max 1 (Real.log (3 * q)) with hS
  refine ⟨K * (24 / (c / 2) ^ 4) + (S ^ 2 + 1) * Real.exp (c / 2 * S), c / 2, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  set s := Real.sqrt (Real.log u) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = Real.log u := Real.sq_sqrt hlu
  have hF : 0 < u * Real.exp (-(c / 2) * s) := by positivity
  have hp1 : 0 ≤ K * (24 / (c / 2) ^ 4) := by positivity
  have hp2 : 0 ≤ (S ^ 2 + 1) * Real.exp (c / 2 * S) := by positivity
  rw [mul_assoc]
  rcases le_total S s with h | h
  · have e := hl s ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
    rw [hsq, Real.exp_log hu0] at e
    have a := Real.pow_div_factorial_le_exp (c / 2 * s) (by positivity) 4
    have a' : s ^ 4 ≤ 24 / (c / 2) ^ 4 * Real.exp (c / 2 * s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [this, mul_pow] at a
      linarith
    refine e.trans ?_
    calc K * s ^ 4 * (u * Real.exp (-c * s))
        ≤ K * (24 / (c / 2) ^ 4 * Real.exp (c / 2 * s)) * (u * Real.exp (-c * s)) := by gcongr
      _ = K * (24 / (c / 2) ^ 4) * (u * (Real.exp (c / 2 * s) * Real.exp (-c * s))) := by ring
      _ = K * (24 / (c / 2) ^ 4) * (u * Real.exp (-(c / 2) * s)) := by
          rw [← Real.exp_add]; congr 3; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hF.le
  · refine (PsiFix.norm_psi0_le χ u (by linarith)).trans ?_
    have a1 : 1 ≤ Real.exp (c / 2 * S) * Real.exp (-(c / 2) * s) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have a2 : Real.log u + 1 ≤ S ^ 2 + 1 := by
      rw [← hsq]; nlinarith
    calc u * (Real.log u + 1) ≤ u * ((S ^ 2 + 1) * (Real.exp (c / 2 * S) * Real.exp (-(c / 2) * s))) :=
          mul_le_mul_of_nonneg_left (a2.trans (le_mul_of_one_le_right (by positivity) a1)) hu0.le
      _ = (S ^ 2 + 1) * Real.exp (c / 2 * S) * (u * Real.exp (-(c / 2) * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hF.le
end GlobalTheory.Mem.An
