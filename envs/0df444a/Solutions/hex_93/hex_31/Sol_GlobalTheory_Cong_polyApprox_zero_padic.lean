-- Prove2me | solution 1 for GlobalTheory.Cong.polyApprox_zero_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:02.72387+00:00
-- url     : https://prove2.me/submissions/da796d7b-03c6-431f-ac18-2e1d7a6d0fb7

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Theorems.hex_cf.hex_2c.Thm_GlobalTheory_Cong_polyApprox_of_uniform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]
variable [NormOneClass k] [IsUltrametricDist k]
namespace GlobalTheory.Cong
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    PolyApprox (fun _ : Unit => (0 : ℚ_[p])) {θ | ∃ n : ℕ, θ = fun _ => (p : ℚ_[p]) ^ (n + 1)} ∧
      (fun _ : Unit => (0 : ℚ_[p])) ∉ {θ : Unit → ℚ_[p] | ∃ n : ℕ, θ = fun _ => (p : ℚ_[p]) ^ (n + 1)} := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn : ∀ n : ℕ, ‖(p : ℚ_[p]) ^ n‖ = ((p : ℝ)⁻¹) ^ n := fun n => by rw [norm_pow, Padic.norm_p]
  constructor
  · refine polyApprox_of_uniform (fun _ => by simp) fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    refine ⟨fun _ => (p : ℚ_[p]) ^ (n + 1), ⟨n, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hpn]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp.le)
    · rw [zero_sub, norm_neg, hpn]
      calc ((p : ℝ)⁻¹) ^ (n + 1) ≤ ((p : ℝ)⁻¹) ^ n :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp.le) (Nat.le_succ n)
        _ ≤ ε := hn.le
  · rintro ⟨n, hn⟩
    have := congrFun hn ()
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact pow_ne_zero (n + 1) hp0 this.symm
end GlobalTheory.Cong
