-- Prove2me | solution 1 for Formalism.L2.Th1.GD.MulRing_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:51:05.849712+00:00
-- url     : https://prove2.me/submissions/7b0b4859-d4ff-4815-bcf6-19ab32c5b809

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing
import Theorems.hex_50.hex_dd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_indep_sqrt
import Theorems.hex_68.hex_1d.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_sqrt_sq
import Theorems.hex_de.hex_bd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_odd_b
import Theorems.hex_7e.hex_ab.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_dvd_of_prim
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open GramFrameMultiplicativityLemmas
namespace Formalism.L2.Th1.GD
theorem _root_.solution : MulRing := by
  intro a b c d ha hd lam hlam hOK z hz
  have hw1 : (cmL a b d ha hd lam hlam).ω₁ = lam * (a : ℂ) := rfl
  have hw2 : (cmL a b d ha hd lam hlam).ω₂ = lam * Formalism.L2.Th1.F.cmTheta b d := rfl
  obtain ⟨x, y, e1⟩ := PeriodPair.mem_lattice.mp (hz _ (cmL a b d ha hd lam hlam).ω₁_mem_lattice)
  obtain ⟨x', y', e2⟩ := PeriodPair.mem_lattice.mp (hz _ (cmL a b d ha hd lam hlam).ω₂_mem_lattice)
  rw [hw1, hw2] at e1 e2
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hS := sqrt_sq d
  unfold Formalism.L2.Th1.F.cmTheta at e1 e2
  set S : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ) with hSdef
  have f1 : (x : ℂ) * a + y * (((b : ℂ) + S) / 2) = z * a := by
    apply mul_left_cancel₀ hlam
    linear_combination e1
  have f2 : (x' : ℂ) * a + y' * (((b : ℂ) + S) / 2) = z * (((b : ℂ) + S) / 2) := by
    apply mul_left_cancel₀ hlam
    linear_combination e2
  have key : (((4 * a * a * x' + 2 * a * y' * b - 2 * x * a * b - y * (b * b - d) : ℤ)) : ℂ)
      + ((2 * a * y' - 2 * x * a - 2 * y * b : ℤ) : ℂ) * S = 0 := by
    push_cast
    linear_combination 4 * (a : ℂ) * f2 - 2 * ((b : ℂ) + S) * f1 + (y : ℂ) * hS
  obtain ⟨k1, k2⟩ := indep_sqrt hd _ _ key
  have h0 := hOK.1
  have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb : (a : ℤ) ∣ y * b := by
    refine ⟨y' - x, ?_⟩
    have h2 : (2 : ℤ) * (y * b) = 2 * ((a : ℤ) * (y' - x)) := by linear_combination (-1 : ℤ) * k2
    exact mul_left_cancel₀ two_ne_zero h2
  have hc : (a : ℤ) ∣ y * c := by
    refine ⟨-x', ?_⟩
    have h2 : (4 * (a : ℤ)) * (y * c) = (4 * (a : ℤ)) * ((a : ℤ) * (-x')) := by
      linear_combination k1 - b * k2 + y * h0
    exact mul_left_cancel₀ (mul_ne_zero four_ne_zero haZ) h2
  obtain ⟨y₀, hy₀⟩ := dvd_of_prim hOK y hb hc
  obtain ⟨k, hk⟩ := odd_b hOK
  have hom : omegaK d = (1 + S) / 2 := rfl
  refine ⟨x + y₀ * k, y₀, ?_⟩
  rw [hom]
  apply mul_right_cancel₀ haC
  rw [← f1, hy₀, hk]
  push_cast
  ring
end Formalism.L2.Th1.GD
