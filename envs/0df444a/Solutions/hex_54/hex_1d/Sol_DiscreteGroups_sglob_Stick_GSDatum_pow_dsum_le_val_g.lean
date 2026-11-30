-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.pow_dsum_le_val_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:31.517128+00:00
-- url     : https://prove2.me/submissions/989dfe86-2e82-4299-a293-c67fe1d7cfd5

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
import Theorems.hex_ea.hex_91.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_mul_le
import Theorems.hex_a6.hex_6b.Thm_DiscreteGroups_sglob_Stick_GSDatum_gaussSum_pow_p
import Theorems.hex_d7.hex_d3.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_add_inv_708cbf59b14c
import Theorems.hex_53.hex_d2.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
import Theorems.hex_d9.hex_6d.Thm_DiscreteGroups_sglob_Stick_GSDatum_pow_le_val_g_small
import Theorems.hex_44.hex_f3.Thm_DiscreteGroups_sglob_Stick_dsum_of_lt
import Theorems.hex_b9.hex_c7.Thm_DiscreteGroups_sglob_Stick_dsum_rec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution {a : ℕ} (ha : a < p ^ f - 1) :
    Q.intValuation (D.ζ - 1) ^ dsum p a ≤ Q.intValuation (D.g a) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · rw [dsum_of_lt hp (by omega)]
      exact D.pow_le_val_g_small ha
    · have hdiv : a / p < a := Nat.div_lt_self h0 hp
      have hmod : a % p ≤ a := Nat.mod_le a p
      have hdec : (D.ω ^ a)⁻¹ = (D.ω ^ (a % p))⁻¹ * ((D.ω ^ (a / p))⁻¹) ^ p := by
        rw [inv_pow, ← pow_mul, ← D.ω_pow_add_inv, mul_comm (a / p) p, Nat.mod_add_div]
      have hne : (D.ω ^ (a % p))⁻¹ * ((D.ω ^ (a / p))⁻¹) ^ p ≠ 1 := by
        rw [← hdec]
        exact D.ω_pow_inv_ne_one h0 ha
      have h2 := D.val_mul_le hne
      rw [← hdec, D.gaussSum_pow_p] at h2
      have h3 : Q.intValuation (D.g (a % p)) * Q.intValuation (D.g (a / p)) ≤
          Q.intValuation (D.g a) := h2
      rw [dsum_rec hp a, pow_add]
      exact le_trans (mul_le_mul' (D.pow_le_val_g_small (by omega)) (ih _ hdiv (by omega))) h3
end DiscreteGroups.sglob.Stick.GSDatum
