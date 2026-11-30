-- Prove2me | solution 1 for Formalism.L2.Pj.LPb.pb_eq_JK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:01.030154+00:00
-- url     : https://prove2.me/submissions/231e9ef9-ec13-4117-b3ee-951d4c1c856f

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Theorems.hex_1d.hex_fd.Thm_Formalism_L2_Pj_LPb_w0K_sq
import Theorems.hex_a6.hex_d7.Thm_Formalism_L2_Pj_LPb_map_JK
import Theorems.hex_b0.hex_08.Thm_Formalism_L2_Pj_LPb_JK_mul
import Theorems.hex_ee.hex_62.Thm_Formalism_L2_Pj_LPb_QE_mul
import Theorems.hex_58.hex_af.Thm_Formalism_L2_Pj_LPb_QE_map_bar
import Theorems.hex_dd.hex_35.Thm_Formalism_L2_Pj_LPb_absNorm_span_p
import Theorems.hex_63.hex_8e.Thm_Formalism_L2_Pj_LPb_span_p_ne_top
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
namespace Formalism.L2.Pj.LPb
theorem _root_.solution {p : ℕ} (hp : SplitOK D p) (pb : HeightOneSpectrum (𝓞 D.host.K))
    (hpb : (p : 𝓞 D.host.K) ∈ pb.asIdeal) :
    ∃ e : ℤ, (p : ℤ) ∣ e ^ 2 - e + mE D ∧ IsCoprime (1 - 2 * e) (p : ℤ) ∧ pb.asIdeal = JK D p e := by
  have key : ∀ e : ℤ, (p : ℤ) ∣ e ^ 2 - e + mE D → IsCoprime (1 - 2 * e) (p : ℤ) →
      w0K D - (e : 𝓞 D.host.K) ∈ pb.asIdeal → pb.asIdeal = JK D p e := by
    intro e he1 he2 hmem
    have hJ : JK D p e ≤ pb.asIdeal := by
      rw [JK, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact hpb
      · rw [Set.mem_singleton_iff.1 hz]; exact hmem
    have hN := congrArg Ideal.absNorm (JK_mul D p e he1 he2)
    rw [map_mul, absNorm_span_p] at hN
    have h1 : Ideal.absNorm (JK D p e) ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]
      intro htop
      exact pb.isPrime.ne_top (top_le_iff.1 (htop ▸ hJ))
    have h2 : Ideal.absNorm (JK D p (1 - e)) ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]
      intro htop
      have hm := map_JK D p (1 - e)
      rw [htop, Ideal.map_top] at hm
      have hb := QE_map_bar D p (1 - e)
      rw [← hm, Ideal.map_top, sub_sub_cancel] at hb
      have hmulE := QE_mul D p e he1 he2
      rw [← hb, ← hm, Ideal.top_mul] at hmulE
      exact span_p_ne_top D hp.1 hmulE.symm
    obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ hN)
    have hi1 : i = 1 := by
      interval_cases i
      · rw [pow_zero] at hieq; exact absurd hieq h1
      · rfl
      · exfalso
        rw [hieq] at hN
        exact h2 (Nat.eq_of_mul_eq_mul_left (by have := hp.1.pos; positivity) (hN.trans (mul_one _).symm))
    rw [hi1, pow_one] at hieq
    have hprime : (JK D p e).IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rw [hieq]; exact hp.1.prime.irreducible)
    have hne : JK D p e ≠ ⊥ := by
      intro h
      rw [h, Ideal.absNorm_bot] at hieq
      exact hp.1.ne_zero hieq.symm
    exact ((hprime.isMaximal hne).eq_of_le pb.isPrime.ne_top hJ).symm
  set c := cRoot D p
  have hc1 := cRoot_spec D hp
  have hc2 := cRoot_coprime D hp
  have hd1 : (p : ℤ) ∣ (1 - c) ^ 2 - (1 - c) + mE D := by
    have : (1 - c) ^ 2 - (1 - c) + (mE D : ℤ) = c ^ 2 - c + mE D := by ring
    rw [this]; exact hc1
  have hd2 : IsCoprime (1 - 2 * (1 - c)) (p : ℤ) := by
    have : 1 - 2 * (1 - c) = -(1 - 2 * c) := by ring
    rw [this]; exact hc2.neg_left
  obtain ⟨t, ht⟩ := hc1
  have hprod : (w0K D - (c : 𝓞 D.host.K)) * (w0K D - ((1 - c : ℤ) : 𝓞 D.host.K)) ∈ pb.asIdeal := by
    have e1 : (w0K D - (c : 𝓞 D.host.K)) * (w0K D - ((1 - c : ℤ) : 𝓞 D.host.K)) =
        (p : 𝓞 D.host.K) * (-(t : 𝓞 D.host.K)) := by
      have hw := w0K_sq D
      have ht' : ((c ^ 2 - c + mE D : ℤ) : 𝓞 D.host.K) = ((p * t : ℤ) : 𝓞 D.host.K) := by rw [ht]
      push_cast at ht' ⊢
      linear_combination hw - ht'
    rw [e1]; exact Ideal.mul_mem_right _ _ hpb
  rcases pb.isPrime.mem_or_mem hprod with h | h
  · exact ⟨c, ⟨t, ht⟩, hc2, key c ⟨t, ht⟩ hc2 h⟩
  · exact ⟨1 - c, hd1, hd2, key (1 - c) hd1 hd2 h⟩
end Formalism.L2.Pj.LPb
