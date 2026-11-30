-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.val_g_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:56.769082+00:00
-- url     : https://prove2.me/submissions/52c2686c-c0d9-42e7-bf2a-bdbe8880c387

import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Theorems.hex_25.hex_94.Thm_DiscreteGroups_sglob_Stick_GSDatum_exists_g_one_eq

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
theorem _root_.solution (h : 1 < p ^ f - 1) : Q.intValuation (D.g 1) = Q.intValuation (D.ζ - 1) := by
  obtain ⟨y, hy, hg⟩ := D.exists_g_one_eq h
  have hn : -1 + y ∉ Q.asIdeal := by
    intro hm
    have h1 : (1 : A) ∈ Q.asIdeal := by
      have := Q.asIdeal.sub_mem hy hm
      simpa using this
    exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  rw [hg, map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hn, mul_one]
end DiscreteGroups.sglob.Stick.GSDatum
