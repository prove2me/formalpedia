-- Prove2me | solution 1 for WlocSk.AQ.wave_packet_l1_l2_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:23:52.178853+00:00
-- url     : https://prove2.me/submissions/3bf9b4f9-6ef7-4da1-b3bd-79489afb8ad4

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_e0.hex_4c.Thm_WlocSk_AQ_wave_packet_l1_finite
import Theorems.hex_45.hex_d2.Thm_WlocSk_AQ_wave_packet_l2_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (hSG : SGrp) (hPU : PiUnit) (hSig : SigmaG) (hSP : SProd) (hDec : Decay)
    (hWR : WRightInv) (hNU : NUnimod) (hAB : ABound) : WavePacketL1L2 := by
  intro k r z c u v b H _ _ _ σ Vp _ _ _ π w μG μS ν μW μN hyp hR hCW x₀ hx₀ ξ
  exact ⟨wave_packet_l1_finite hSG hPU hSig hSP hDec hCW hyp hx₀ ξ,
    wave_packet_l2_finite hSG hPU hSig hSP hDec hWR hNU hAB hR hCW hyp hx₀ ξ⟩
end WlocSk.AQ
