-- Prove2me | solution 1 for GlobalTheory.Mem.exc_dvd_prod_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:10:12.780961+00:00
-- url     : https://prove2.me/submissions/469abd77-6cb4-4dbc-934c-df73e18131e6

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution {g e l r : ℕ} (hg : 1 ≤ g) (h1 : 1 ≤ e) (hr : e ≤ r) (h : Formalism.CyclotomicNorms.Exc g e l) :
    l ∣ ∏ i ∈ Finset.range r, (g ^ (i + 1) - 1) := by
  have hv : padicValNat l (g ^ e - 1) ≠ 0 := by
    intro h0
    have h2 := h.2
    rw [h0, mul_zero, pow_zero] at h2
    have := Nat.one_le_pow e g hg
    omega
  have h3 : g ^ e - 1 ∣ ∏ i ∈ Finset.range r, (g ^ (i + 1) - 1) := by
    have := Finset.dvd_prod_of_mem (fun i => g ^ (i + 1) - 1) (Finset.mem_range.2 (show e - 1 < r by omega))
    rwa [Nat.sub_add_cancel h1] at this
  exact ((dvd_pow_self l hv).trans pow_padicValNat_dvd).trans h3
end GlobalTheory.Mem
