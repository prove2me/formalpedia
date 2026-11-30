-- Prove2me | solution 1 for KStar.Ram.rootWeight_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:33.439117+00:00
-- url     : https://prove2.me/submissions/4b9192e9-01a6-4764-a962-c8f1255ac1a3

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Filtration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
private lemma filt_gcd_eq {t : ℕ} (ht : t ≤ N.factorization l) :
    Nat.gcd N (ordCompl[l] N * l ^ t) = ordCompl[l] N * l ^ t := by
  apply Nat.gcd_eq_right
  calc ordCompl[l] N * l ^ t ∣ ordCompl[l] N * l ^ N.factorization l :=
        Nat.mul_dvd_mul_left _ (pow_dvd_pow _ ht)
    _ = N := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self N l
private lemma filt_mem_ker_iff {d e : ℕ} (hd : d ∣ N) (he : N = e * d) (g : (ZMod N)ˣ) :
    g ∈ (ZMod.unitsMap hd).ker ↔ addOrderOf ((g : ZMod N) - 1) ∣ e := by
  have he0 : e ≠ 0 := by
    rintro rfl
    exact NeZero.ne N (by simpa using he)
  have h1 : g ∈ (ZMod.unitsMap hd).ker ↔ ZMod.castHom hd (ZMod d) ((g : ZMod N) - 1) = 0 := by
    rw [MonoidHom.mem_ker, Units.ext_iff, map_sub, map_one, sub_eq_zero]
    rfl
  rw [h1, addOrderOf_dvd_iff_nsmul_eq_zero]
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective ((g : ZMod N) - 1)
  rw [← hn, map_natCast, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [he]
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he0)).symm
private lemma filt_mem_higher {t : ℕ} (ht : t ≤ N.factorization l) (g : (ZMod N)ˣ) :
    g ∈ higherUnits N l t ↔ addOrderOf ((g : ZMod N) - 1) ∣ l ^ (N.factorization l - t) := by
  apply filt_mem_ker_iff
  rw [filt_gcd_eq l ht, mul_left_comm, ← pow_add, Nat.sub_add_cancel ht, mul_comm]
  exact (Nat.ordProj_mul_ordCompl_eq_self N l).symm
private lemma filt_card_ker {d : ℕ} (hd : d ∣ N) :
    Nat.card (ZMod.unitsMap hd).ker * Nat.totient d = Nat.totient N := by
  haveI : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hd⟩
  have h := Subgroup.card_mul_index (ZMod.unitsMap hd).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hd),
    Subgroup.card_top] at h
  simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using h
private lemma filt_card_higher {t : ℕ} (ht : t ≤ N.factorization l) :
    Nat.card (higherUnits N l t) * Nat.totient (l ^ t) =
      Nat.totient (l ^ N.factorization l) := by
  have hl : l.Prime := Fact.out
  have h := filt_card_ker (Nat.gcd_dvd_left N (ordCompl[l] N * l ^ t))
  have hc : Nat.Coprime l (ordCompl[l] N) := Nat.coprime_ordCompl hl (NeZero.ne N)
  have hN : Nat.totient N = Nat.totient (l ^ N.factorization l) * Nat.totient (ordCompl[l] N) := by
    rw [← Nat.totient_mul (hc.pow_left _), Nat.ordProj_mul_ordCompl_eq_self]
  have hpos : 0 < Nat.totient (ordCompl[l] N) :=
    Nat.totient_pos.mpr (Nat.ordCompl_pos l (NeZero.ne N))
  change Nat.card (higherUnits N l t) * _ = _ at h
  rw [filt_gcd_eq l ht, Nat.totient_mul (hc.pow_left t).symm, hN] at h
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h]; ring
private lemma filt_telescope {v k : ℕ} (hk : k < v) :
    ∑ t ∈ Finset.range (k + 1), (Nat.totient (l ^ t) : ℚ) / (Nat.totient (l ^ v) : ℚ) =
      1 / (Nat.totient (l ^ (v - k)) : ℚ) := by
  have hl : l.Prime := Fact.out
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h1 : ∑ t ∈ Finset.range (k + 1), Nat.totient (l ^ t) = l ^ k := by
    rw [← Nat.sum_divisors_prime_pow hl, Nat.sum_totient]
  rw [h1]
  obtain ⟨j, rfl⟩ : ∃ j, v = k + j + 1 := ⟨v - k - 1, by omega⟩
  have : k + j + 1 - k = j + 1 := by omega
  rw [this, Nat.totient_prime_pow_succ hl, Nat.totient_prime_pow_succ hl]
  have h2 : ((l - 1 : ℕ) : ℚ) ≠ 0 := by
    have := hl.two_le
    exact Nat.cast_ne_zero.mpr (by omega)
  have h3 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  push_cast
  field_simp
  ring
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (g : (ZMod N)ˣ) (hg : g ≠ 1) :
    rootWeight l (addOrderOf ((g : ZMod N) - 1)) =
      ∑ t ∈ Finset.range (N.factorization l),
        Set.indicator (higherUnits N l t : Set (ZMod N)ˣ)
          (fun _ => 1 / (Nat.card (higherUnits N l t) : ℚ)) g := by
  classical
  have hl : l.Prime := Fact.out
  have hm1 : addOrderOf ((g : ZMod N) - 1) ≠ 1 := by
    rw [Ne, AddMonoid.addOrderOf_eq_one_iff, sub_eq_zero]
    exact fun h => hg (Units.ext h)
  have hmN : addOrderOf ((g : ZMod N) - 1) ∣ N := by
    simpa using addOrderOf_dvd_card (x := (g : ZMod N) - 1)
  unfold rootWeight
  split_ifs with h
  · obtain ⟨-, s, hs⟩ := h
    have hs1 : s ≠ 0 := by rintro rfl; exact hm1 (by simpa using hs)
    have hsv : s ≤ N.factorization l := by
      rw [hs] at hmN
      exact (hl.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hmN
    have h1 : ∀ t ∈ Finset.range (N.factorization l),
        Set.indicator (higherUnits N l t : Set (ZMod N)ˣ)
          (fun _ => 1 / (Nat.card (higherUnits N l t) : ℚ)) g =
        if t < N.factorization l - s + 1 then
          (Nat.totient (l ^ t) : ℚ) / (Nat.totient (l ^ N.factorization l) : ℚ) else 0 := by
      intro t ht
      have ht' := (Finset.mem_range.mp ht).le
      have h2 := filt_mem_higher l ht' g
      rw [hs, Nat.pow_dvd_pow_iff_le_right hl.one_lt] at h2
      rw [Set.indicator_apply]
      refine if_congr (h2.trans (by omega)) ?_ rfl
      rw [← filt_card_higher l ht']
      have h3 : (Nat.totient (l ^ t) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hl.pos _)).ne'
      have h4 : (Nat.card (higherUnits N l t) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have : (Finset.range (N.factorization l)).filter (fun t => t < N.factorization l - s + 1) =
        Finset.range (N.factorization l - s + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, filt_telescope l (by omega), hs, Nat.sub_sub_self hsv]
  · symm
    refine Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hm => h ⟨hm1, ?_⟩) _
    have h2 := (filt_mem_higher l (Finset.mem_range.mp ht).le g).mp hm
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hl).mp h2
    exact ⟨s, hs⟩
end KStar.Ram
