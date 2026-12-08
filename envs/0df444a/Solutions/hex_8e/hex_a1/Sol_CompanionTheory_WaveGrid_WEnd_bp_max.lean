-- Prove2me | solution 1 for CompanionTheory.WaveGrid.WEnd.bp_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:09.321912+00:00
-- url     : https://prove2.me/submissions/41f33815-8745-4b4c-9cca-8824e7927d2c

import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.Coef CompanionTheory.WaveGrid.WAt
open CompanionTheory.WaveGrid.MomL (mnr momL)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT Wsp Box gap_of_box)
open scoped ENNReal
namespace CompanionTheory.WaveGrid.WEnd
theorem _root_.solution {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    {p : KB.Pl P Wp Wq} {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} {b C C' : ℝ} {n₀ p₀ A : ℕ} (hb : 1 ≤ b) (hC : C ≤ C')
    (hA : 2 * p₀ + n₀ ≤ A) (h : TBB.ThmBpAt p f b C n₀ p₀) (γ : Formalism.FourierDecayAlt.C.LPt) (hγ : D.IsLocPt γ (P.r + 1))
    (hG : 0 < TBB.Gp p γ) : ENNReal.ofReal (TBB.Ew p (fun _ => 1) f (P.r + 1) [] γ) ≤
      ENNReal.ofReal (b ^ (C' * ((2 * P.r + 2 : ℕ) : ℝ) ^ 4) * max 1 (1 / TBB.Gp p γ) ^ A) * TBB.jN2 p f := by
  refine (h γ hγ hG).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right hC (by positivity))) ?_
    (pow_nonneg (inv_nonneg.2 hG.le) _) (Real.rpow_nonneg (by linarith) _)
  exact (pow_le_pow_left₀ (inv_nonneg.2 hG.le) (by rw [one_div]; exact le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hA)
end CompanionTheory.WaveGrid.WEnd
