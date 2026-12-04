-- Prove2me | solution 1 for GlobalTheory.QLog.KLift.in_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:34:19.279934+00:00
-- url     : https://prove2.me/submissions/ee2e9a20-5ce9-424a-be40-68f1bfc303aa

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_76.hex_b3.Thm_GlobalTheory_QLog_KLift_ker_of_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
variable {p : ℕ} [hp : Fact p.Prime] {B O Q C : Type} [CommRing B] [CommRing Q] [CommRing O]
  [Algebra B Q] [CommRing C] [Algebra O C] {θ : B →+* O} (F : IsFrame p Q θ)
  (G : IsFrame p C (RingHom.id O)) {Θ : Q →+* C}
  (hΘ : ∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b))
include G hΘ
theorem solution {σ : Type} (h : MvPowerSeries σ Q) (hi : In (⊤ : Ideal B) h) (h0 : map Θ h = 0) :
    In (RingHom.ker θ) h := by
  intro α
  obtain ⟨b, -, e⟩ := hi α
  refine ⟨b, RingHom.mem_ker.2 (ker_of_alg G hΘ b ?_), e⟩
  rw [← e, ← coeff_map, h0, map_zero]
