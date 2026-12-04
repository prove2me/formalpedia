-- Prove2me | solution 1 for GlobalTheory.SplitUnram.natCast_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:32.603689+00:00
-- url     : https://prove2.me/submissions/28c7e53f-c162-486f-abc7-4f53aeb41779

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_SplitUnram_absNorm_span_invol
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory GlobalTheory.SplitUnram
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.SplitUnram
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (s : 𝓞 E →+* 𝓞 E) (a : 𝓞 E) (p : ℕ),
    (∀ x, s (s x) = x) → p.Prime → a * s a = (p : 𝓞 E) → IsCoprime a (s a) →
    2 * (divs a).card = Module.finrank ℚ E → (∀ P ∈ divs a, Ideal.absNorm P.asIdeal = p) →
    ∀ P ∈ divs a, ((p : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 := by
  intro E _ _ s a p hs hp ha hcop hcard hN P hP hmem
  classical
  have hp0 : (p : 𝓞 E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (ha ▸ hp0)
  have hnorm : Ideal.absNorm (Ideal.span {a}) = p ^ (divs a).card := by
    have h1 : Ideal.absNorm (Ideal.span {a}) ^ 2 = (p ^ (divs a).card) ^ 2 := by
      rw [← pow_mul, mul_comm, hcard, ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast, ← ha,
        ← Ideal.span_singleton_mul_span_singleton, map_mul, absNorm_span_invol s hs, sq]
    exact Nat.pow_left_injective two_ne_zero h1
  have haP : a ∈ P.asIdeal := (mem_divs ha0 P).1 hP
  have ha2 : a ∈ P.asIdeal ^ 2 := by
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : a = u * a ^ 2 + v * (p : 𝓞 E) := by
      rw [← ha]
      linear_combination (-a) * huv
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow haP 2)) (Ideal.mul_mem_left _ _ hmem)
  have hd1 : P.asIdeal ^ 2 ∣ Ideal.span {a} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact ha2
  have hd2 : ∏ Q ∈ (divs a).erase P, Q.asIdeal ∣ Ideal.span {a} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P _ Q _ hPQ
      exact (HeightOneSpectrum.isCoprime_of_ne P Q hPQ)
    · intro Q hQ
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (mem_divs ha0 Q).1 (Finset.mem_of_mem_erase hQ)
  have hc : IsCoprime (P.asIdeal ^ 2) (∏ Q ∈ (divs a).erase P, Q.asIdeal) := by
    refine IsCoprime.pow_left (IsCoprime.prod_right fun Q hQ => ?_)
    exact HeightOneSpectrum.isCoprime_of_ne P Q (Finset.ne_of_mem_erase hQ).symm
  have hd := map_dvd Ideal.absNorm (hc.mul_dvd hd1 hd2)
  rw [hnorm, map_mul, map_pow, map_prod, hN P hP,
    Finset.prod_congr rfl (fun Q hQ => hN Q (Finset.mem_of_mem_erase hQ)), Finset.prod_const, ← pow_add,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd
  have h3 := Finset.card_erase_add_one hP
  omega
end GlobalTheory.SplitUnram
