-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_exists_lift_ampleChart_5b828ba027de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:25:59.823968+00:00
-- url     : https://prove2.me/submissions/7d0ba1da-6846-41e7-af5c-02733318290d

import Mathlib
import Definitions.hex_85.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionSystems
import Definitions.hex_17.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionBundle
import Theorems.hex_56.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ne_zero_of_redAt_div_388ce3c8bed3
import Theorems.hex_b6.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_div_084462a2e36e
import Theorems.hex_ac.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_inv_eb034c1f50b6
import Theorems.hex_1e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_pow_1a166d5f2d71
import Theorems.hex_0a.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_redSys_iff_92a10ff1c7af
import Theorems.hex_b3.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redSys_pow_6339957ad07c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {K' : Type w} [Field K']
  [Algebra k K'] {N : ℕ} {x : Fin (N + 1) → Ω} {y : Fin (N + 1) → K'}
  (hsp : primeOf (S := k) x ≤ primeOf (S := k) y) (hxy : ∀ i, y i ≠ 0 → x i ≠ 0)
  {Nb : LineBundle k x} {r : ℕ} {h : Fin (r + 1) → Ω}
include hsp
variable {g : Ω}
variable {σ : Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (hg : RedGood hxy Nb.toSubSystem g) (Q' : LineBundle k y)
    (hQ : Q'.toSubSystem = redSys hxy Nb.toSubSystem g) (hσ : σ / g ∈ locAt k x y)
    (hσr : redAt k x y (σ / g) ≠ 0) (I : Chart y) {a : K'}
    (ha : a ∈ ampleChart Q'.toSubSystem 1 (redAt k x y (σ / g)) I) :
    ∃ e ∈ ampleChart Nb.toSubSystem 1 σ (liftChart hxy I), redAt k x y e = a := by
  obtain ⟨n, hn⟩ := ha
  have hpow := redSys_pow hsp hxy hg n
  rw [one_mul, hQ, ← hpow.2, mem_redSys_iff hsp hxy hpow.1] at hn
  obtain ⟨q, hq, hqa⟩ := hn
  have hσ0 := ne_zero_of_redAt_div hsp hσ hσr
  have hg0 : g ≠ 0 := fun h0 => (locAt_inv hsp hσ hσr).1 (by rw [h0, div_zero])
  refine ⟨q / σ ^ n, ⟨n, by rw [one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hσ0)]; exact hq⟩, ?_⟩
  have hσn := locAt_pow hsp hσ n
  have hσnr : redAt k x y ((σ / g) ^ n) ≠ 0 := by rw [hσn.2]; exact pow_ne_zero _ hσr
  have heq : q / σ ^ n = q / g ^ n / (σ / g) ^ n := by rw [div_pow]; field_simp
  rw [heq, (locAt_div hsp (hpow.1 I q hq) hσn.1 hσnr).2, hqa, hσn.2,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hσr)]
end GroundTheory.Heights₂.Heights.Kleiman
