-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.minkowskiBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:41:36.333082+00:00
-- url     : https://prove2.me/submissions/1e316884-3c8a-49da-abd9-6755252b40ca

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_0f.hex_9e.Thm_GlobalTheory_MinkowskiExact_card_two_group_dvd
import Theorems.hex_b3.hex_fe.Thm_GlobalTheory_MinkowskiExact_exp_eq
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_MinkowskiOrder_card_dvd_prod
import Theorems.hex_36.hex_b7.Thm_GlobalTheory_MinkowskiOrder_exists_prime_gen
import Theorems.hex_df.hex_92.Thm_GlobalTheory_MinkowskiOrder_sum_odd
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_MinkowskiOrder_val_prod
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
open MinkowskiOrder
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution : Formalism.HermitianLatticeCounting.S6.MinkowskiBound := by
  intro n G hG
  have hc : Nat.card G ≠ 0 := Nat.card_pos.ne'
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  haveI := Fact.mk hp
  have hle : k ≤ n / (p - 1) + padicValNat p (n / (p - 1)).factorial := by
    by_cases h2 : p = 2
    · subst h2
      obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 hk
      haveI := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card] at hK
      have h := card_two_group_dvd ((Units.coeHom _).comp (G.subtype.comp K.subtype))
        (fun g hg => Subtype.ext (Subtype.ext (Units.ext hg))) hK
      have hf := Nat.factorial_ne_zero n
      rw [padicValNat_dvd_iff_le (by positivity), padicValNat.mul (by positivity) hf,
        padicValNat.prime_pow] at h
      simpa using h
    · obtain ⟨l, hl, hpl, h⟩ := exists_prime_gen p hp h2
      have hp2 := hp.two_le
      refine le_trans ?_ (sum_odd p l hp h2 hl hpl h n)
      rw [← val_prod n p l hp hl (by omega)]
      exact (hp.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hl.one_lt i.2))).1
        (hk.trans (card_dvd_prod n G l hl (by omega)))
  by_cases hpn : p < n + 2
  · rw [exp_eq n p hp] at hle
    refine (pow_dvd_pow p hle).trans ?_
    exact Finset.dvd_prod_of_mem (fun q => q ^ Formalism.HermitianLatticeCounting.S6.minkowskiExp n q)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hpn, hp⟩)
  · rw [Nat.div_eq_of_lt (by omega)] at hle
    have : k = 0 := by simpa using hle
    rw [this, pow_zero]
    exact one_dvd _
end GlobalTheory.MinkowskiExact
