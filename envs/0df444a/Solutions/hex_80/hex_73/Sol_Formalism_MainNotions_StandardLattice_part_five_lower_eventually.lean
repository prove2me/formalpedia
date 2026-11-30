-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_lower_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:26:29.876132+00:00
-- url     : https://prove2.me/submissions/4a562e77-cbfe-46b6-b173-eed417bed30b

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_3e.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogWeightMinusLogBBound
import Theorems.hex_cf.hex_cc.Thm_Formalism_MainNotions_StandardLattice_part_five_lower_at_scale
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (eps C0 CY : ℝ) (heps : 0 < eps) :
    ∃ x0 : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → x0 ≤ sc.x → MassRatio₂ D → VolumeEqMass₂ D → SigmaDegreeTwoSidedBoundOfGap D →
      PartFourSectionBData D sc 8192 C0 → ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataA D sc C0 CY Δ w → ∀ u : D.what₂.Word,
        lowS D sc w ≤ logXuD D u := by
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, ∀ x, x0 ≤ x → 2 * (Real.log 8 + 1 + Real.log x) ≤ x ^ eps := by
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 / eps + 2 * (Real.log 8 + 1) + 1 := ⟨_, rfl⟩
    have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hd : 0 < 4 / eps := div_pos (by norm_num) heps
    have hA1 : 1 ≤ A := by rw [hA]; linarith
    have hA0 : 0 < A := by linarith
    refine ⟨A ^ (2 / eps), fun x hx => ?_⟩
    have hx0pos : 0 < A ^ (2 / eps) := Real.rpow_pos_of_pos hA0 _
    have hxpos : 0 < x := lt_of_lt_of_le hx0pos hx
    have he : (2 / eps) * (eps / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 eps, div_self (mul_pos heps two_pos).ne']
    have hyA : A ≤ x ^ (eps / 2) := by
      calc A = (A ^ (2 / eps)) ^ (eps / 2) := by rw [← Real.rpow_mul hA0.le, he, Real.rpow_one]
        _ ≤ x ^ (eps / 2) := Real.rpow_le_rpow hx0pos.le hx (by linarith)
    have hy2 : x ^ eps = (x ^ (eps / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      congr 1
      push_cast
      ring
    have hlog : Real.log x ≤ x ^ (eps / 2) / (eps / 2) := Real.log_le_rpow_div hxpos.le (by linarith)
    rw [div_div_eq_mul_div] at hlog
    have h2 : 2 * Real.log x ≤ 4 / eps * x ^ (eps / 2) := by
      have e : x ^ (eps / 2) * 2 / eps * 2 = 4 / eps * x ^ (eps / 2) := by ring
      linarith
    have hy0 : 0 ≤ x ^ (eps / 2) := le_trans hA0.le hyA
    have hmul1 := mul_le_mul_of_nonneg_left hyA hy0
    have hmul2 := mul_le_mul_of_nonneg_left (le_trans hA1 hyA) (by linarith : (0 : ℝ) ≤ 2 * (Real.log 8 + 1))
    rw [hy2]
    rw [hA] at hmul1
    nlinarith
  refine ⟨x0, fun D sc hse hxx h2b h2v h3 h4B Δ w hA u => ?_⟩
  apply part_five_lower_at_scale D sc C0 CY _ h2b h2v h3 h4B Δ w hA u
  have hLd : sc.L = sc.x ^ sc.eps := rfl
  rw [hLd, hse]
  exact hx0 sc.x hxx
end Formalism.MainNotions.StandardLattice
