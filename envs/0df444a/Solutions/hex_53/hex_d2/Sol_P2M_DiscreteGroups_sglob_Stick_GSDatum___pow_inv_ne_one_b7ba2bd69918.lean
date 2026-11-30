-- Prove2me | solution 1 for P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:05:48.908408+00:00
-- url     : https://prove2.me/submissions/3df61a70-eeab-4752-847a-744910d8c5c4

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
import Theorems.hex_cb.hex_7e.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f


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
theorem _root_.solution {a : ℕ} (h0 : 0 < a) (ha : a < p ^ f - 1) : (D.ω ^ a)⁻¹ ≠ 1 := by
  rw [Ne, inv_eq_one]
  exact D.ω_pow_ne_one h0 ha
end DiscreteGroups.sglob.Stick.GSDatum
