-- Prove2me | solution 1 for GlobalTheory.QLog.KLift.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:36.425703+00:00
-- url     : https://prove2.me/submissions/4f65c1f6-519e-44a9-9e00-c0505d53d0f4

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
include F G hΘ
namespace GlobalTheory.QLog.KLift
theorem _root_.solution {σ : Type} (α : σ →₀ ℕ) (hα : α ≠ 0) (c : C)
    (hc : ∀ j, ∃ o : O, (α j : C) * c = algebraMap O C o) :
    ∃ q : Q, Θ q = c ∧ ∀ j, ∃ b : B, (α j : Q) * q = algebraMap B Q b := by
  have hpp := hp.out
  obtain ⟨j₀, hj₀, hmin⟩ := α.support.exists_min_image (fun j => (α j).factorization p)
    (Finsupp.support_nonempty_iff.2 hα)
  have hne : α j₀ ≠ 0 := Finsupp.mem_support_iff.1 hj₀
  set k := (α j₀).factorization p with hk
  have hdvd : ∀ j, p ^ k ∣ α j := by
    intro j
    by_cases hj : α j = 0
    · rw [hj]; exact dvd_zero _
    · exact (hpp.pow_dvd_iff_le_factorization hj).2 (hmin j (Finsupp.mem_support_iff.2 hj))
  set m := α j₀ / p ^ k with hmdef
  have hm : α j₀ = p ^ k * m := (Nat.mul_div_cancel' (hdvd j₀)).symm
  have hcop : Nat.Coprime m p := (Nat.coprime_ordCompl hpp hne).symm
  obtain ⟨u, hu⟩ := G.unit_coprime m hcop
  obtain ⟨o, ho⟩ := hc j₀
  obtain ⟨b, hb⟩ := F.surj (o * ↑u⁻¹)
  obtain ⟨v, hv⟩ := F.unit_p.pow k
  refine ⟨↑v⁻¹ * algebraMap B Q b, ?_, fun j => ?_⟩
  · have e1 : (p : C) ^ k * c = algebraMap O C (o * ↑u⁻¹) := by
      have hmC : (m : C) = algebraMap O C ↑u := by rw [hu, map_natCast]
      have hui : algebraMap O C ↑u * algebraMap O C ↑u⁻¹ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [map_mul, ← ho, hm, Nat.cast_mul, Nat.cast_pow, hmC]
      linear_combination (-((p : C) ^ k * c)) * hui
    have e2 : (p : C) ^ k * Θ (↑v⁻¹ * algebraMap B Q b) = algebraMap O C (o * ↑u⁻¹) := by
      rw [← hb, ← hΘ, ← map_natCast Θ p, ← map_pow, ← map_mul, ← hv, Units.mul_inv_cancel_left]
    exact (G.unit_p.pow k).mul_left_cancel (e2.trans e1.symm)
  · obtain ⟨n, hn⟩ := hdvd j
    refine ⟨(n : B) * b, ?_⟩
    have hvv : (↑v : Q) * ↑v⁻¹ = 1 := Units.mul_inv v
    rw [hn, Nat.cast_mul, Nat.cast_pow, map_mul, map_natCast, ← hv]
    linear_combination ((n : Q) * algebraMap B Q b) * hvv
end GlobalTheory.QLog.KLift
