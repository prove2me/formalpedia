-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.val_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:35.49089+00:00
-- url     : https://prove2.me/submissions/a50e1c78-fcde-4122-9e35-ae54e1377f74

import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Theorems.hex_18.hex_22.Thm_DiscreteGroups_sglob_Stick_GSDatum_g_zero
import Theorems.hex_54.hex_1d.Thm_DiscreteGroups_sglob_Stick_GSDatum_pow_dsum_le_val_g
import Theorems.hex_46.hex_f9.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_g_mul_val_g_compl
import Theorems.hex_1a.hex_d1.Thm_DiscreteGroups_sglob_Stick_dsum_compl
import Theorems.hex_44.hex_f3.Thm_DiscreteGroups_sglob_Stick_dsum_of_lt
import Theorems.hex_e6.hex_53.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841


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
    Q.intValuation (D.g a) = Q.intValuation (D.ζ - 1) ^ dsum p a := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · rw [D.g_zero, dsum_of_lt hp2 (by omega)]; simp
  have hb : p ^ f - 1 - a < p ^ f - 1 := by omega
  have h1 := D.pow_dsum_le_val_g ha
  have h2 := D.pow_dsum_le_val_g hb
  have h3 := D.val_g_mul_val_g_compl h0 ha
  have h4 := dsum_compl hp2 f a ha.le
  have hπ := D.val_ζ_sub_one_ne_zero
  rw [← h4, pow_add] at h3
  refine le_antisymm ?_ h1
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < Q.intValuation (D.ζ - 1) ^ dsum p (p ^ f - 1 - a) :=
    zero_lt_iff.2 (pow_ne_zero _ hπ)
  have : Q.intValuation (D.ζ - 1) ^ dsum p a * Q.intValuation (D.ζ - 1) ^ dsum p (p ^ f - 1 - a) <
      Q.intValuation (D.g a) * Q.intValuation (D.g (p ^ f - 1 - a)) :=
    mul_lt_mul hlt h2 hpos zero_le
  exact absurd h3 this.ne'
end DiscreteGroups.sglob.Stick.GSDatum
