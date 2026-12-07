-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajGm.gm_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:20.740594+00:00
-- url     : https://prove2.me/submissions/c596b17c-5f89-4092-bee5-b6993bff6327

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Theorems.hex_e0.hex_e1.Thm_GlobalTheory_CompanionTheory_MajGm_measurable_kern
import Theorems.hex_17.hex_dc.Thm_GlobalTheory_CompanionTheory_MajGm_measurable_gm
import Theorems.hex_0d.hex_ce.Thm_GlobalTheory_CompanionTheory_MajGm_finite_Q
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_CompanionTheory_MajGm_lint_rows
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_CompanionTheory_MajGm_inner_le
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm
namespace GlobalTheory.CompanionTheory.MajGm
theorem _root_.solution : ∀ (ε K : ℝ) (m : ℕ), 0 < ε → 0 ≤ K →
    (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern ε T₀ z) ≤ ENNReal.ofReal K) →
    3 ≤ m → 2 * ε ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β →
      ∫⁻ h : M22, ENNReal.ofReal (gm ε β m h) ≤ ENNReal.ofReal (C * β ^ (-ε)) := by
  intro ε K m hε hK hker hm3 hm
  have hQ := finite_Q m hm3
  set Q : ENNReal := ∫⁻ x : ℂ, ENNReal.ofReal (((1 + ‖x‖) ^ m)⁻¹) with hQdef
  refine ⟨Real.pi * K * K * Q.toReal, by positivity, fun β hβ => ?_⟩
  have hβε : 0 < β ^ (-ε) := Real.rpow_pos_of_pos hβ _
  have hmeas : Measurable fun h : M22 => ENNReal.ofReal (gm ε β m h) :=
    (measurable_gm ε β m).ennreal_ofReal
  have hf : Measurable fun u : ℂ =>
      ENNReal.ofReal (β ^ (-ε) * Real.pi * K) * ENNReal.ofReal (kern ε 1 u) :=
    ((measurable_kern ε 1).ennreal_ofReal).const_mul _
  have hg : Measurable fun x : ℂ => ENNReal.ofReal (((1 + ‖x‖) ^ m)⁻¹) := by
    refine Measurable.ennreal_ofReal ?_
    fun_prop
  rw [lint_rows _ hmeas]
  calc ∫⁻ a : ℂ × ℂ, ∫⁻ v : ℂ, ∫⁻ y : ℂ, ENNReal.ofReal (gm ε β m ![![a.1, a.2], ![v, y]])
      ≤ ∫⁻ a : ℂ × ℂ, (ENNReal.ofReal (β ^ (-ε) * Real.pi * K) * ENNReal.ofReal (kern ε 1 a.1)) *
          ENNReal.ofReal (((1 + ‖a.2‖) ^ m)⁻¹) :=
        lintegral_mono fun a => inner_le ε K β m hε hK hβ (hker β hβ) hm a.1 a.2
    _ = (∫⁻ u : ℂ, ENNReal.ofReal (β ^ (-ε) * Real.pi * K) * ENNReal.ofReal (kern ε 1 u)) * Q := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable
    _ ≤ (ENNReal.ofReal (β ^ (-ε) * Real.pi * K) * ENNReal.ofReal K) * Q := by
        rw [lintegral_const_mul _ (measurable_kern ε 1).ennreal_ofReal]
        gcongr
        exact hker 1 one_pos
    _ = ENNReal.ofReal (Real.pi * K * K * Q.toReal * β ^ (-ε)) := by
        have hQt : Q = ENNReal.ofReal Q.toReal := (ENNReal.ofReal_toReal hQ.ne).symm
        conv_lhs => rw [hQt]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
end GlobalTheory.CompanionTheory.MajGm
