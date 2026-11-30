-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.val_g_mul_val_g_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:20:15.317677+00:00
-- url     : https://prove2.me/submissions/8f7deb7e-a782-480d-8558-f2d9699325a3

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
import Theorems.hex_53.hex_d2.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
import Theorems.hex_ce.hex_0e.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_neg_one
import Theorems.hex_39.hex_69.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_p
import Theorems.hex_3d.hex_69.Thm_DiscreteGroups_sglob_Stick_psi_isPrimitive
import Theorems.hex_d8.hex_ef.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_card_696d2fb43ded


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
theorem _root_.solution {a : ℕ} (h0 : 0 < a) (ha : a < p ^ f - 1) :
    Q.intValuation (D.g a) * Q.intValuation (D.g (p ^ f - 1 - a)) =
      Q.intValuation (D.ζ - 1) ^ (f * (p - 1)) := by
  have hprim : D.ψ.IsPrimitive := psi_isPrimitive p k D.ζ D.prim
  have hne := D.ω_pow_inv_ne_one h0 ha
  have hinv : (D.ω ^ (p ^ f - 1 - a))⁻¹ = ((D.ω ^ a)⁻¹)⁻¹ := by
    rw [inv_inv, inv_eq_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel ha.le, D.ω_pow_card]
  have hcard := gaussSum_mul_gaussSum_eq_card hne hprim
  have hshift := gaussSum_mulShift ((D.ω ^ a)⁻¹)⁻¹ D.ψ (-1 : kˣ)
  have hψ : AddChar.mulShift D.ψ ((-1 : kˣ) : k) = D.ψ⁻¹ := by
    rw [AddChar.inv_mulShift]; simp
  rw [hψ] at hshift
  have hv : Q.intValuation (gaussSum ((D.ω ^ a)⁻¹)⁻¹ D.ψ⁻¹) =
      Q.intValuation (gaussSum ((D.ω ^ a)⁻¹)⁻¹ D.ψ) := by
    rw [← hshift, map_mul]
    have : (((-1 : kˣ) : k)) = -1 := by simp
    rw [this, val_neg_one, one_mul]
  unfold g
  rw [hinv, ← hv, ← map_mul, hcard, D.card_eq, Nat.cast_pow, map_pow, D.val_p, ← pow_mul,
    mul_comm f]
end DiscreteGroups.sglob.Stick.GSDatum
