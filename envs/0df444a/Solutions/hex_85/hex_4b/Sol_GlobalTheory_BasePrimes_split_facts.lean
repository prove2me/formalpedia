-- Prove2me | solution 1 for GlobalTheory.BasePrimes.split_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:22.856869+00:00
-- url     : https://prove2.me/submissions/450590e9-e372-4f64-8d0e-f594c17f57ae

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_25.hex_be.Thm_GlobalTheory_BasePrimes_prod_absNorm_divs_dvd
import Theorems.hex_b7.hex_51.Thm_GlobalTheory_BasePrimes_absNorm_eq_of_split
import Theorems.hex_17.hex_4f.Thm_GlobalTheory_BasePrimes_card_divs_map_le
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BasePrimes
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.BasePrimes
theorem _root_.solution (s : 𝓞 E →+* 𝓞 E) (hs : ∀ x, s (s x) = x) {p f : ℕ} (hp : p.Prime)
    (hf : Module.finrank ℚ E = 2 * f) (h : (placesOver E p).ncard = Module.finrank ℚ E) {a : 𝓞 E}
    (ha : a * s a = (p : 𝓞 E)) :
    IsCoprime a (s a) ∧ ((divs a).card = f ∧ ∀ P ∈ divs a, Ideal.absNorm P.asIdeal = p) ∧
      ((divs (s a)).card = f ∧ ∀ P ∈ divs (s a), Ideal.absNorm P.asIdeal = p) := by
  classical
  have hp0 : (p : 𝓞 E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (ha ▸ hp0)
  have hb0 : s a ≠ 0 := right_ne_zero_of_mul (ha ▸ hp0)
  have hsurj : Function.Surjective s := fun x => ⟨s x, hs x⟩
  have hc : (divs (p : 𝓞 E)).card = Module.finrank ℚ E := by
    rw [← h, ← Set.ncard_coe_finset]
    congr 1
    ext P
    exact mem_divs hp0 P
  have hna : ∀ P ∈ divs a, Ideal.absNorm P.asIdeal = p := fun P hP =>
    absNorm_eq_of_split hp hc P (ha ▸ Ideal.mul_mem_right _ _ ((mem_divs ha0 P).1 hP))
  have hnb : ∀ P ∈ divs (s a), Ideal.absNorm P.asIdeal = p := fun P hP =>
    absNorm_eq_of_split hp hc P (ha ▸ Ideal.mul_mem_left _ _ ((mem_divs hb0 P).1 hP))
  have hU : divs (p : 𝓞 E) = divs a ∪ divs (s a) := by
    ext P
    rw [Finset.mem_union, mem_divs hp0, mem_divs ha0, mem_divs hb0, ← ha]
    exact P.isPrime.mul_mem_iff_mem_or_mem
  have hle : (divs a).card + (divs (s a)).card ≤ Module.finrank ℚ E := by
    have h1 := prod_absNorm_divs_dvd ha0
    have h2 := prod_absNorm_divs_dvd hb0
    rw [Finset.prod_congr rfl hna, Finset.prod_const] at h1
    rw [Finset.prod_congr rfl hnb, Finset.prod_const] at h2
    have h3 := mul_dvd_mul h1 h2
    rw [← pow_add, ← map_mul, Ideal.span_singleton_mul_span_singleton, ha, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank] at h3
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h3
  have hui := Finset.card_union_add_card_inter (divs a) (divs (s a))
  rw [← hU, hc] at hui
  have e1 := card_divs_map_le s hsurj ha0 hb0
  have e2 := card_divs_map_le s hsurj hb0 (by rw [hs]; exact ha0)
  rw [hs] at e2
  have hint : divs a ∩ divs (s a) = ∅ := Finset.card_eq_zero.1 (by omega)
  refine ⟨?_, ⟨by omega, hna⟩, ⟨by omega, hnb⟩⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hM, hle'⟩ := Ideal.exists_le_maximal _ hne
  have haM : a ∈ M := hle' (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
  have hbM : s a ∈ M := hle' (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (s a)))
  have hM0 : M ≠ ⊥ := fun h0 => ha0 (by rwa [h0, Ideal.mem_bot] at haM)
  have hmem : (⟨M, hM.isPrime, hM0⟩ : HeightOneSpectrum (𝓞 E)) ∈ divs a ∩ divs (s a) :=
    Finset.mem_inter.2 ⟨(mem_divs ha0 _).2 haM, (mem_divs hb0 _).2 hbM⟩
  rw [hint] at hmem
  exact Finset.notMem_empty _ hmem
end GlobalTheory.BasePrimes
