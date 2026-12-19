-- Prove2me | solution 1 for Gaps246.prime_pair_crt_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:50:58.486517+00:00
-- url     : https://prove2.me/submissions/fee48894-8b5c-45f6-86a9-b8be77494a97

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
import Mathlib
set_option maxHeartbeats 3500000
/- Also adapted from Axiom Math PrimeGapsLib (Apache 2.0), NumberTheory/PrimeCountingInterval, Sieve/Common/PrimeWindow and Sieve/S2m/CRT. -/
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license. Authors: Axiom Math.
Adapted CRT lemmas from PrimeGapsLib Sieve/CRT and Sieve/S1/CRT.
Added the finite support, integer conversion and absolute error assembly.
-/
section
open Finset

namespace Int


theorem coprime_of_modEq {a r M : ℤ} (hmod : a ≡ r [ZMOD M]) (hcop : IsCoprime r M) :
    IsCoprime a M := by
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.1 hmod
  rw [show a = r + M * (-s) by linarith]
  exact hcop.add_mul_left_left (-s)


theorem crt2 (a b : ℤ) (hab : IsCoprime a b) (r1 r2 : ℤ) :
    ∃ x : ℤ, x ≡ r1 [ZMOD a] ∧ x ≡ r2 [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨r1 * (v * b) + r2 * (u * a), Int.modEq_iff_dvd.2 ⟨r1 * u - r2 * u, ?_⟩,
    Int.modEq_iff_dvd.2 ⟨r2 * v - r1 * v, ?_⟩⟩
  · linear_combination (-r1) * huv
  · linear_combination (-r2) * huv


theorem crt2_equiv (a b : ℤ) (hab : IsCoprime a b) (x : ℤ) (p : ℤ) :
    (p ≡ x [ZMOD a] ∧ p ≡ x [ZMOD b]) ↔ p ≡ x [ZMOD a * b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hab.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩⟩


theorem crt_equiv {ι : Type*} (s : Finset ι) (M R : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ x : ℤ, ∀ p, (∀ i ∈ s, p ≡ R i [ZMOD M i]) ↔ p ≡ x [ZMOD ∏ i ∈ s, M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun p ↦ by simp [Int.ModEq]⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj hij ↦
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcopP : IsCoprime (M a) (∏ i ∈ s, M i) := IsCoprime.prod_right fun i hi ↦
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    obtain ⟨y, hy1, hy2⟩ := crt2 (M a) (∏ i ∈ s, M i) hcopP (R a) x
    refine ⟨y, fun p ↦ ?_⟩
    rw [Finset.prod_insert ha, ← crt2_equiv (M a) (∏ i ∈ s, M i) hcopP y p]
    refine ⟨fun hp ↦ ⟨(hp a (mem_insert_self a s)).trans hy1.symm,
      ((hx p).mp fun i hi ↦ hp i (mem_insert_of_mem hi)).trans hy2.symm⟩, ?_⟩
    rintro ⟨hpa, hps⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hpa.trans hy1
    · exact (hx p).mpr (hps.trans hy2) i hi'

end Int

namespace Nat


theorem abs_sub_cast_eq_dist (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = ((a.dist b : ℕ) : ℝ) := by
  rcases le_total a b with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))]
    push_cast [Nat.cast_sub hle]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    push_cast [Nat.cast_sub hle]
    ring

end Nat

namespace PrimeGaps


theorem primeFactor_large (N : ℝ) (m p : ℕ) (hcop : Nat.Coprime m (primorial ⌊D₀ N⌋₊))
    (hp : p.Prime) (hpm : p ∣ m) : D₀ N < (p : ℝ) := by
  have hpW : ¬ p ∣ primorial ⌊D₀ N⌋₊ := fun hpW ↦
    hp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hpm hcop).eq_one_of_dvd hpW)
  by_contra! hle
  refine hpW ?_
  unfold primorial
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor hle), hp⟩


theorem lcm_prime_factor_large {k : ℕ} (N : ℝ) (d e : Fin k → ℕ)
    (hcd : (∏ i, d i).Coprime (primorial ⌊D₀ N⌋₊))
    (hce : (∏ i, e i).Coprime (primorial ⌊D₀ N⌋₊))
    (i : Fin k) (p : ℕ) (hp : p.Prime) (hpi : p ∣ Nat.lcm (d i) (e i)) :
    D₀ N < (p : ℝ) := by
  rcases hp.dvd_mul.mp (hpi.trans (Nat.lcm_dvd_mul (d i) (e i))) with hpd | hpe
  · exact primeFactor_large N (∏ i, d i) p hcd hp
      (hpd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
  · exact primeFactor_large N (∏ i, e i) p hce hp
      (hpe.trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))


theorem D0_tendsto_atTop : Filter.Tendsto D₀ Filter.atTop Filter.atTop := by
  unfold D₀
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)


theorem exists_shift_gap_threshold {k : ℕ} (h : Fin k → ℕ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ i j : Fin k, i ≠ j → ((h i).dist (h j) : ℝ) + 1 ≤ D₀ N := by
  set T : ℝ := (∑ p : Fin k × Fin k, ((h p.1).dist (h p.2) : ℝ)) + 1 with hT
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (D0_tendsto_atTop.eventually_ge_atTop T)
  refine ⟨max M 3, le_max_right _ _, fun N hN i j hij ↦ ?_⟩
  have hbig : T ≤ D₀ N := hM N (le_trans (le_max_left _ _) hN)
  have hle : ((h i).dist (h j) : ℝ) ≤ ∑ p : Fin k × Fin k, ((h p.1).dist (h p.2) : ℝ) :=
    Finset.single_le_sum (f := fun p : Fin k × Fin k ↦ ((h p.1).dist (h p.2) : ℝ))
      (fun p _ ↦ by positivity) (Finset.mem_univ (i, j))
  rw [hT] at hbig
  linarith

end PrimeGaps
open Filter Int Nat Topology Real
open scoped Finset
namespace Int


private lemma aux_count_modeq (a b q : ℤ) (hq : 0 < q) (r : ℤ) :
    #{n ∈ (Finset.Ico a b) | n ≡ r [ZMOD q]} =
      #(Finset.Ico (⌈((a - r : ℤ) : ℚ) / q⌉) (⌈((b - r : ℤ) : ℚ) / q⌉)) := by
  have h := Int.Ico_filter_modEq_card a b hq r
  rw [← Int.toNat_eq_max] at h
  rw [Int.card_Ico]
  push_cast at h ⊢
  exact_mod_cast h


private lemma aux_count_bound (a b q : ℤ) (hq : 0 < q) (r : ℤ) (hab : a ≤ b) :
    |(#{n ∈ (Finset.Ico a b) | n ≡ r [ZMOD q]} : ℝ) - ((b : ℝ) - a) / q| ≤ 1 := by
  rw [aux_count_modeq a b q hq r]
  set A := ((a : ℝ) - r) / q with hA
  set B := ((b : ℝ) - r) / q with hB
  have ecA : ⌈((a - r : ℤ) : ℚ) / q⌉ = ⌈A⌉ := by
    rw [← Rat.ceil_cast (α := ℝ) (((a - r : ℤ) : ℚ) / q)]; congr 1; rw [hA]; push_cast; ring
  have ecB : ⌈((b - r : ℤ) : ℚ) / q⌉ = ⌈B⌉ := by
    rw [← Rat.ceil_cast (α := ℝ) (((b - r : ℤ) : ℚ) / q)]; congr 1; rw [hB]; push_cast; ring
  have hAB : A ≤ B := by rw [hA, hB]; gcongr
  have hcd : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_le_ceil hAB
  have hcard : (#(Finset.Ico ⌈A⌉ ⌈B⌉) : ℝ) = (⌈B⌉ : ℝ) - ⌈A⌉ := by
    rw [Int.card_Ico]
    exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ ⌈B⌉ - ⌈A⌉ by omega)
  have hBA : ((b : ℝ) - a) / q = B - A := by rw [hA, hB]; field_simp; ring
  rw [ecA, ecB, hcard, hBA, abs_le]
  have ha := Int.le_ceil A
  have hb := Int.le_ceil B
  have ha' := Int.ceil_lt_add_one A
  have hb' := Int.ceil_lt_add_one B
  constructor <;> linarith

end Int

namespace PrimeGaps



def qMod {k : ℕ} (W : ℕ) (d e : Fin k → ℕ) : ℕ := W * ∏ i, Nat.lcm (d i) (e i)


def PairwiseCoprimeModuli {k : ℕ} (W : ℕ) (m : Fin k → ℕ) : Prop :=
  Pairwise (Function.onFun Nat.Coprime (Fin.cons W m : Fin (k + 1) → ℕ))


noncomputable def Scount {k : ℕ} (H : Fin k → ℕ) (N W v₀ : ℕ) (d e : Fin k → ℕ) : ℕ :=
  #{n ∈ (Finset.Ioc (N : ℤ) (2 * N : ℤ)) |
      (n : ℤ) ≡ (v₀ : ℤ) [ZMOD (W : ℤ)] ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣ (n + H i)}


lemma lem_qMod_pos {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (hW : 0 < W) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) : 0 < qMod W d e :=
  Nat.mul_pos hW <| Finset.prod_pos fun i _ ↦ Nat.lcm_pos (hd i) (he i)

lemma lem_coprime_branch {k : ℕ} (H : Fin k → ℕ) (N W : ℕ) (v₀ : ℕ) (d e : Fin k → ℕ)
    (hW : 0 < W) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hpc : PairwiseCoprimeModuli W (fun i ↦ Nat.lcm (d i) (e i))) :
    |(Scount H N W v₀ d e : ℝ) - N / (qMod W d e : ℝ)| ≤ 1 := by
  classical
  set fnat : Fin (k + 1) → ℕ := Fin.cons W (fun i ↦ Nat.lcm (d i) (e i)) with hfnat
  set M : Fin (k + 1) → ℤ := fun j ↦ ((fnat j : ℕ) : ℤ) with hM
  set Rres : Fin (k + 1) → ℤ := Fin.cons (v₀ : ℤ) (fun i ↦ - H i) with hRres
  have hcopZ : ∀ a b : Fin (k + 1), a ≠ b → IsCoprime (M a) (M b) := fun a b hab ↦ by
    rw [hM, Nat.isCoprime_iff_coprime]; exact hpc hab
  have hqprodNat : (∏ j, fnat j) = qMod W d e := by rw [hfnat, Fin.prod_cons]; rfl
  have hqprod : ((qMod W d e : ℕ) : ℤ) = ∏ j, M j := by rw [← hqprodNat, Nat.cast_prod]
  obtain ⟨r₀, hr₀iff⟩ := Int.crt_equiv (Finset.univ : Finset (Fin (k + 1))) M Rres
      (fun i _ j _ hij ↦ hcopZ i j hij)
  have hjiff : ∀ n : ℤ, (∀ j, n ≡ Rres j [ZMOD M j]) ↔ n ≡ r₀ [ZMOD (∏ j, M j)] := fun n ↦ by
    simpa [Finset.mem_univ] using hr₀iff n
  have hPjiff : ∀ n : ℤ, ((n : ℤ) ≡ (v₀ : ℤ) [ZMOD (W : ℤ)] ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣
        (n + H i)) ↔
      (∀ j, n ≡ Rres j [ZMOD M j]) := by
    intro n
    constructor
    · rintro ⟨h0, hi⟩ j
      refine Fin.cases ?_ ?_ j
      · simpa only [hRres, hM, hfnat, Fin.cons_zero] using h0
      · intro i
        simp only [hRres, hM, hfnat, Fin.cons_succ]
        rw [Int.modEq_iff_dvd, show -(H i : ℤ) - n = -(n + H i) by ring]
        exact dvd_neg.mpr (hi i)
    · refine fun h ↦ ⟨by simpa only [hRres, hM, hfnat, Fin.cons_zero] using h 0, fun i ↦ ?_⟩
      have hs := h i.succ
      simp only [hRres, hM, hfnat, Fin.cons_succ] at hs
      rw [Int.modEq_iff_dvd, show -(H i : ℤ) - n = -(n + H i) by ring, dvd_neg] at hs
      exact hs
  have hPiff : ∀ n : ℤ, ((n : ℤ) ≡ (v₀ : ℤ) [ZMOD (W : ℤ)] ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣
        (n + H i)) ↔
      n ≡ r₀ [ZMOD ((qMod W d e : ℕ) : ℤ)] := fun n ↦ by rw [hPjiff n, hjiff n, hqprod]
  set q : ℤ := ((qMod W d e : ℕ) : ℤ) with hqdef
  have hqpos : 0 < q := by rw [hqdef]; exact_mod_cast lem_qMod_pos W d e hW hd he
  set qr : ℝ := (qMod W d e : ℝ) with hqrdef
  have hqr_eq : (q : ℝ) = qr := by rw [hqdef, hqrdef]; push_cast; ring
  have hScount : Scount H N W v₀ d e =
      #{n ∈ (Finset.Ioc (N : ℤ) (2 * N : ℤ)) | n ≡ r₀ [ZMOD q]} := by
    unfold Scount
    exact congrArg _ (Finset.filter_congr fun n _ ↦ by simpa only [hqdef] using hPiff n)
  have hset : Finset.Ioc (N : ℤ) (2 * N : ℤ) = Finset.Ico (N + 1 : ℤ) (2 * N + 1 : ℤ) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hScount, hset]
  have hb := Int.aux_count_bound (N + 1 : ℤ) (2 * N + 1 : ℤ) q hqpos r₀ (by omega)
  have hlength : (((2 * N + 1 : ℤ) : ℝ) - ((N + 1 : ℤ) : ℝ)) / (q : ℝ) = (N : ℝ) / qr := by
    rw [hqr_eq]; push_cast; ring
  rwa [hlength] at hb


lemma lem_noncoprime_branch {k : ℕ} (H : Fin k → ℕ)
    (hHinj : Function.Injective H) (N W : ℕ) (v₀ : ℕ) (d e : Fin k → ℕ)
    (hW : W = primorial ⌊D₀ N⌋₊)
    (hbig : ∀ (i : Fin k) (p : ℕ), p.Prime → p ∣ Nat.lcm (d i) (e i) → (D₀ N) < (p : ℝ))
    (hthresh : ∀ i j : Fin k, i ≠ j → (|((H i : ℤ) - (H j : ℤ))| : ℝ) ≤ D₀ N)
    (hnpc : ¬ PairwiseCoprimeModuli W (fun i ↦ Nat.lcm (d i) (e i))) :
    Scount H N W v₀ d e = 0 := by
  rw [PairwiseCoprimeModuli, Pairwise] at hnpc
  push Not at hnpc
  obtain ⟨a, b, hab, hncop⟩ := hnpc
  set f : Fin (k + 1) → ℕ := Fin.cons W (fun i ↦ Nat.lcm (d i) (e i)) with hf
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hncop
  have hpa : p ∣ f a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ f b := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpW_le : p ∣ W → (p : ℝ) ≤ (⌊D₀ N⌋₊ : ℝ) := fun hpW ↦ by
    exact_mod_cast (hp.dvd_primorial_iff (n := ⌊D₀ N⌋₊)).mp (hW ▸ hpW)
  have hcross : ∀ i : Fin k, p ∣ W → p ∣ Nat.lcm (d i) (e i) → False := by
    intro i hpW hpi
    have h1 : D₀ N < (p : ℝ) := hbig i p hp hpi
    have h2 : (p : ℝ) ≤ (⌊D₀ N⌋₊ : ℝ) := hpW_le hpW
    rcases le_or_gt 0 (D₀ N) with hpos | hneg
    · linarith [Nat.floor_le hpos]
    · rw [Nat.floor_eq_zero.mpr (by linarith : D₀ N < 1), Nat.cast_zero] at h2
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith
  have hdiag : ∀ i j : Fin k, i ≠ j → p ∣ Nat.lcm (d i) (e i) → p ∣ Nat.lcm (d j) (e j) →
      Scount H N W v₀ d e = 0 := by
    intro i j hij hpi hpj
    unfold Scount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro n - ⟨-, hdvd⟩
    have hsub : (p : ℤ) ∣ ((H i : ℤ) - (H j : ℤ)) := by
      simpa using dvd_sub ((Int.natCast_dvd_natCast.mpr hpi).trans (hdvd i))
        ((Int.natCast_dvd_natCast.mpr hpj).trans (hdvd j))
    have hne : ((H i : ℤ) - (H j : ℤ)) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij (hHinj (by exact_mod_cast h))
    have hple : (p : ℝ) ≤ (|((H i : ℤ) - (H j : ℤ))| : ℝ) := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hsub)
    linarith [hbig i p hp hpi, hthresh i j hij]
  rcases Fin.eq_zero_or_eq_succ a with ha | ⟨i, ha⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with hb | ⟨j, hb⟩ <;>
    subst ha <;> subst hb <;> simp only [hf, Fin.cons_zero, Fin.cons_succ] at hpa hpb
  · exact absurd rfl hab
  · exact (hcross j hpa hpb).elim
  · exact (hcross i hpb hpa).elim
  · exact hdiag i j (fun h ↦ hab (by rw [h])) hpa hpb


lemma lem_threshold_exists {k : ℕ} (H : Fin k → ℕ) : ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ i j : Fin k, i ≠ j → (|((H i : ℤ) - (H j : ℤ))| : ℝ) ≤ D₀ N := by
  obtain ⟨N₀, hN₀3, hN₀⟩ := exists_shift_gap_threshold H
  refine ⟨N₀, hN₀3, fun N hN i j hij ↦ ?_⟩
  rw [show (|((H i : ℤ) - (H j : ℤ))| : ℝ) = ((H i).dist (H j) : ℝ) by
    push_cast; rw [Nat.abs_sub_cast_eq_dist (H i) (H j)]]
  linarith [hN₀ (N : ℝ) hN i j hij]
end PrimeGaps
end
section
open Finset
open Finset

namespace Nat

/-- Number of primes in the interval `(x, y]`. -/

def primeCountingIoc (x y : ℕ) : ℕ := #{n ∈ Ioc x y | n.Prime}

/-- The primes at most `y` that are not at most `x` are exactly the primes in `(x, y]`. -/
theorem primesLE_sdiff_eq_filter_Ioc (x y : ℕ) :
    y.primesLE \ x.primesLE = {n ∈ Ioc x y | n.Prime} := by
  ext p
  by_cases hp : p.Prime <;>
    simp only [mem_sdiff, mem_primesLE, mem_filter, mem_Ioc, hp, and_true, and_false,
      not_false_eq_true]
  omega

/-- Counting the primes in `(x, y]` and then those at most `x` counts the primes at most `y`. -/
theorem primeCountingIoc_add_primeCounting {x y : ℕ} (h : x ≤ y) :
    primeCountingIoc x y + x.primeCounting = y.primeCounting := by
  simpa only [primeCountingIoc, ← primesLE_sdiff_eq_filter_Ioc, primesLE_card_eq_primeCounting]
    using card_sdiff_add_card_eq_card (primesLE_mono h)

/-- The number of primes in `(x, y]` is the difference of the prime counting function at the
endpoints. -/
theorem primeCountingIoc_eq_sub (x y : ℕ) :
    primeCountingIoc x y = y.primeCounting - x.primeCounting := by
  rcases le_or_gt x y with h | h
  · have := primeCountingIoc_add_primeCounting h
    omega
  · simp [primeCountingIoc, Ioc_eq_empty_of_le h.le,
      Nat.sub_eq_zero_of_le (monotone_primeCounting h.le)]

/-- `primeCountingIoc_eq_sub` in a ring, where the subtraction is not truncated. -/
theorem cast_primeCountingIoc {R : Type*} [AddGroupWithOne R] {x y : ℕ} (h : x ≤ y) :
    (primeCountingIoc x y : R) = y.primeCounting - x.primeCounting := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, primeCountingIoc_add_primeCounting h]

end Nat

/-- Number of primes in the interval `(x, y]` that are congruent to `a` modulo `q`. -/
def ZMod.primeCountingIoc (x y : ℕ) {q : ℕ} (a : ZMod q) : ℕ :=
  #{n ∈ Ioc x y | (n : ℕ).Prime ∧ n = a}

@[inherit_doc] scoped[PrimeGaps] notation "π(" x:max ", " y:max ")" => Nat.primeCountingIoc x y
@[inherit_doc] scoped[PrimeGaps] notation "π(" x:max ", " y:max "; " q:max ", " a:max ")" =>
  ZMod.primeCountingIoc x y (q := q) a

open PrimeGaps

namespace Nat

/-- Error term for the prime number theorem in an interval. -/

noncomputable def primeCountingIocError (x y q : ℕ) : ℝ :=
  1 + ⨆ a : (ZMod q)ˣ, |(π(x, y; q, a) - π(x, y) / q.totient : ℝ)|

end Nat

@[inherit_doc] scoped[PrimeGaps] notation "E(" x:max ", " y:max "; " q:max ")" =>
  Nat.primeCountingIocError x y q

namespace Nat

/-- The supremum inside `primeCountingIocError` is a supremum of nonnegative reals,
over the finite index `(ZMod q)ˣ`, hence bounded above. -/
theorem primeCountingIocError_bddAbove (x y q : ℕ) [NeZero q] :
    BddAbove (Set.range fun a : (ZMod q)ˣ ↦ |(π(x, y; q, a) - π(x, y) / q.totient : ℝ)|) :=
  Set.Finite.bddAbove (Set.finite_range _)

theorem one_le_primeCountingIocError (x y q : ℕ) : 1 ≤ primeCountingIocError x y q :=
  le_add_of_nonneg_right <| Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem primeCountingIocError_nonneg (x y q : ℕ) : 0 ≤ primeCountingIocError x y q :=
  zero_le_one.trans (one_le_primeCountingIocError x y q)

/-- The comparison-with-main-term bound: for every unit residue `a`, the discrepancy
`|π(x, y; q, a) - π(x, y) / φ(q)|` is at most `primeCountingIocError x y q - 1`. -/
theorem abs_sub_div_le_primeCountingIocError_sub_one (x y q : ℕ) [NeZero q] (a : (ZMod q)ˣ) :
    |(π(x, y; q, a) - π(x, y) / q.totient : ℝ)| ≤ primeCountingIocError x y q - 1 := by
  simpa [primeCountingIocError] using le_ciSup (primeCountingIocError_bddAbove x y q) a

end Nat
open scoped Finset
open scoped BigOperators PrimeGaps

namespace PrimeGaps

/-- The prime indicator `χ_𝒫`, real-valued (so we can divide by `φ(q)`). -/
noncomputable def chiP (n : ℤ) : ℝ := if 0 < n ∧ Nat.Prime n.natAbs then 1 else 0

/-- The dyadic window `(N, 2N]`, as a `Finset ℤ`. -/
noncomputable def window (N : ℕ) : Finset ℤ := Finset.Ioc (N : ℤ) (2 * (N : ℤ))

/-- The prime indicator is nonnegative. -/
lemma chiP_nonneg (n : ℤ) : 0 ≤ chiP n := by unfold chiP; split <;> norm_num

/-- The prime indicator is bounded by `1`. -/
lemma chiP_le_one (n : ℤ) : chiP n ≤ 1 := by unfold chiP; split <;> norm_num

/-- On the window every `n` is positive, so `chiP n = if n.natAbs.Prime then 1 else 0`. -/
lemma chiP_of_mem_window {N : ℕ} {n : ℤ} (hn : n ∈ window N) :
    chiP n = if (n.natAbs).Prime then 1 else 0 := by
  have hpos : 0 < n := by
    simp only [window, Finset.mem_Ioc] at hn; omega
  unfold chiP
  simp [hpos]

/-- Arithmetic facts for the `Int.toNat` reindexing of the window. -/
private lemma window_toNat_facts {N : ℕ} {n : ℤ} (hn : n ∈ window N) :
    N < n.toNat ∧ n.toNat ≤ 2 * N ∧ (n.toNat : ℤ) = n ∧ n.toNat = n.natAbs := by
  simp only [window, Finset.mem_Ioc] at hn
  have hpos : (0 : ℤ) ≤ n := by omega
  have hval : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hpos
  have habs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hpos
  exact ⟨by omega, by omega, hval, by omega⟩

/-- `∑_{n ∈ (N, 2N]} χ_𝒫(n) = π(N, 2N]`. -/
theorem windowSum_eq_primeCountingIoc (N : ℕ) :
    (∑ n ∈ window N, chiP n) = (π(N, (2 * N)) : ℝ) := by
  rw [Finset.sum_congr rfl (fun n hn ↦ chiP_of_mem_window hn), Finset.sum_boole,
    Nat.primeCountingIoc, Nat.cast_inj]
  refine Finset.card_nbij' (fun n ↦ n.toNat) (fun m ↦ (m : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    obtain ⟨hb1, hb2, _, hAbs⟩ := window_toNat_facts hn.1
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb1, hb2⟩, by simpa [hAbs] using hn.2⟩
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_Ioc.mpr ⟨by exact_mod_cast hm.1.1, by omega⟩ :
          (m : ℤ) ∈ window N), by simpa using hm.2⟩
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    exact (window_toNat_facts hn.1).2.2.1
  · intro m _; simp

/-- `∑_{n ∈ (N, 2N], n ≡ a (q)} χ_𝒫(n)` counts the primes in `(N, 2N]` in the class `a : ZMod q`. -/
theorem windowFilterSum_eq_zmodCount (N q : ℕ) (a : ℤ) :
    (∑ n ∈ {n ∈ window N | n ≡ a [ZMOD (q : ℤ)]}, chiP n) =
      (ZMod.primeCountingIoc N (2 * N) (a : ZMod q) : ℝ) := by
  rw [Finset.sum_congr rfl (fun n hn ↦ chiP_of_mem_window (Finset.mem_of_mem_filter n hn)),
    Finset.sum_boole, ZMod.primeCountingIoc, Nat.cast_inj]
  refine Finset.card_nbij' (fun n ↦ n.toNat) (fun m ↦ (m : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hn
    obtain ⟨hb1, hb2, hval, hAbs⟩ := window_toNat_facts hn.1.1
    have hmod : n ≡ a [ZMOD (q : ℤ)] := hn.1.2
    rw [← ZMod.intCast_eq_intCast_iff] at hmod
    rw [Finset.mem_coe]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb1, hb2⟩,
      by simpa [hAbs] using hn.2, ?_⟩
    calc ((n.toNat : ℕ) : ZMod q) = ((n.toNat : ℤ) : ZMod q) := by push_cast; ring
      _ = ((n : ℤ) : ZMod q) := by rw [hval]
      _ = ((a : ℤ) : ZMod q) := hmod
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    have hcong : ((m : ℤ)) ≡ a [ZMOD (q : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      calc (((m : ℤ)) : ZMod q) = ((m : ℕ) : ZMod q) := by push_cast; ring
        _ = ((a : ℤ) : ZMod q) := hm.2.2
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨by exact_mod_cast hm.1.1, by omega⟩, hcong⟩ :
        (m : ℤ) ∈ {n ∈ window N | n ≡ a [ZMOD (q : ℤ)]}),
       by simpa using hm.2.1⟩
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hn
    exact (window_toNat_facts hn.1.1).2.2.1
  · intro m _; simp

/-- `(a: ZMod q)` is a unit when `a` is coprime to `q`. -/
lemma isUnit_intCast_of_gcd_eq_one {q : ℕ} {a : ℤ} (ha : Int.gcd a (q : ℤ) = 1) :
    IsUnit (a : ZMod q) :=
  (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr
    (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact ha))


end PrimeGaps

open Int Nat
namespace PrimeGaps

open Finset

/-- The sieve count
`sieveCount := ∑_{N < n ≤ 2N, n ≡ v0 (mod W), [d_i,e_i] | n + h_i ∀ i} χ_P(n + h_m)`. -/
noncomputable def sieveCount {k : ℕ} (h : Fin k → ℤ) (m : Fin k)
    (W : ℕ) (v0 : ℤ) (d e : Fin k → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ {n ∈ window N |
      n ≡ v0 [ZMOD (W : ℤ)] ∧ ∀ i : Fin k, ((Nat.lcm (d i) (e i) : ℤ)) ∣ (n + h i)},
    chiP (n + h m)

/-- For `a₀` coprime to `q ≥ 1`, the count of primes in `(N, 2N]` congruent to `a₀ (mod q)` differs
from `π(N, 2N] / φ(q)` by at most `primeCountingIocError N (2N) q - 1`. -/
theorem iSup_bound (N q : ℕ) (hq : 1 ≤ q) (a₀ : ℤ) (ha₀ : Int.gcd a₀ (q : ℤ) = 1) :
    |(ZMod.primeCountingIoc N (2 * N) (a₀ : ZMod q) : ℝ) -
        (primeCountingIoc N (2 * N) : ℝ) / (Nat.totient q)| ≤
      primeCountingIocError N (2 * N) q - 1 := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨u, hu⟩ := isUnit_intCast_of_gcd_eq_one ha₀
  rw [← hu]
  exact abs_sub_div_le_primeCountingIocError_sub_one N (2 * N) q u

/-- For pairwise coprime admissible moduli, the sieve congruence system on `p` collapses by the
Chinese remainder theorem to a single `p ≡ a₀ [ZMOD q]` with `a₀` coprime to `q`. -/
theorem crt_construct {k : ℕ} (h : Fin k → ℤ) (m : Fin k) (W : ℕ) (v0 : ℤ) (d e : Fin k → ℕ) (q : ℕ)
    (hdm : d m = 1) (hem : e m = 1)
    (hcopW : ∀ i, Nat.Coprime W (Nat.lcm (d i) (e i)))
    (hcopL : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)))
    (hq : q = W * ∏ i, Nat.lcm (d i) (e i))
    (hv0 : ∀ i, Int.gcd (v0 + h i) (W : ℤ) = 1)
    (hsupp : ∀ i, i ≠ m → Int.gcd (h m - h i) ((Nat.lcm (d i) (e i) : ℤ)) = 1) :
    ∃ a₀ : ℤ, Int.gcd a₀ (q : ℤ) = 1 ∧ ∀ p : ℤ, (p ≡ v0 + h m [ZMOD (W : ℤ)] ∧
          ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣ (p - (h m - h i))) ↔ p ≡ a₀ [ZMOD (q : ℤ)] := by
  classical
  set L : Fin k → ℕ := fun i ↦ Nat.lcm (d i) (e i) with hL
  set P : ℕ := ∏ i, L i with hP
  have hMcop : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
      IsCoprime ((L i : ℤ)) ((L j : ℤ)) := by
    intro i _ j _ hij
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, hL] using hcopL i j hij
  obtain ⟨x, hx⟩ := crt_equiv (univ : Finset (Fin k)) (fun i ↦ (L i : ℤ)) (fun i ↦ h m - h i) hMcop
  have hprodcast : (∏ i, (L i : ℤ)) = (P : ℤ) := by rw [hP]; push_cast; rfl
  have hWP : Nat.Coprime W P := by rw [hP]; exact Nat.Coprime.prod_right fun i _ ↦ hcopW i
  have hWPcop : IsCoprime ((W : ℤ)) ((P : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using hWP
  obtain ⟨a₀, ha1, ha2⟩ := crt2 (W : ℤ) (P : ℤ) hWPcop (v0 + h m) x
  have ha₀L : ∀ i, a₀ ≡ (h m - h i) [ZMOD (L i : ℤ)] := fun i ↦
    (hx a₀).mpr (by rw [hprodcast]; exact ha2) i (mem_univ i)
  refine ⟨a₀, ?_, ?_⟩
  · have key : IsCoprime a₀ ((W : ℤ) * (P : ℤ)) := by
      rw [IsCoprime.mul_right_iff]
      refine ⟨coprime_of_modEq ha1 (Int.isCoprime_iff_gcd_eq_one.mpr (hv0 m)), ?_⟩
      rw [hP, Nat.cast_prod]
      refine IsCoprime.prod_right fun i _ ↦ coprime_of_modEq (ha₀L i) ?_
      by_cases hi : i = m
      · have hLm : L i = 1 := by rw [hi]; simp [hL, hdm, hem, Nat.lcm]
        rw [hLm]; exact isCoprime_one_right
      · rw [Int.isCoprime_iff_gcd_eq_one]; exact hsupp i hi
    rw [hq]; push_cast
    rwa [Int.isCoprime_iff_gcd_eq_one] at key
  · intro p
    constructor
    · rintro ⟨hpW, hpL⟩
      have e1 : p ≡ a₀ [ZMOD (W : ℤ)] := hpW.trans ha1.symm
      have hpLmod : ∀ i ∈ (univ : Finset (Fin k)), p ≡ (h m - h i) [ZMOD (L i : ℤ)] := by
        intro i _
        rw [Int.modEq_iff_dvd]
        have hd := hpL i
        rwa [← dvd_neg, neg_sub] at hd
      have hpP : p ≡ x [ZMOD (∏ i, (L i : ℤ))] := (hx p).mp hpLmod
      rw [hprodcast] at hpP
      have e2 : p ≡ a₀ [ZMOD (P : ℤ)] := hpP.trans ha2.symm
      rw [hq]; push_cast
      exact (crt2_equiv (W : ℤ) (P : ℤ) hWPcop a₀ p).mp ⟨e1, e2⟩
    · intro hpq
      rw [hq] at hpq; push_cast at hpq
      obtain ⟨e1, e2⟩ := (crt2_equiv (W : ℤ) (P : ℤ) hWPcop a₀ p).mpr hpq
      refine ⟨e1.trans ha1, fun i ↦ ?_⟩
      have e2' : p ≡ x [ZMOD (∏ i, (L i : ℤ))] := by rw [hprodcast]; exact e2.trans ha2
      have hh := (hx p).mpr e2' i (mem_univ i)
      rw [Int.modEq_iff_dvd] at hh
      rwa [← neg_sub, dvd_neg] at hh

/-- Count of primes in the shifted window `(N + s, 2N + s]` lying in the residue class `a (mod q)`.
With `s = h m`, this is the quantity that `sieveCount` equals after the change of variables
`p = n + h_m`. -/
noncomputable def piShift (N : ℕ) (q : ℕ) (a : ℤ) (s : ℤ) : ℝ :=
  ∑ p ∈ {p ∈ Finset.Ioc ((N : ℤ) + s) (2 * (N : ℤ) + s) | p ≡ a [ZMOD (q : ℤ)]}, chiP p

/-- The change of variables `p = n + h m` identifies `sieveCount h m W v0 d e N` with
`piShift N q a₀ (h m)`. -/
theorem sieveCount_eq_piShift {k : ℕ} (h : Fin k → ℤ) (m : Fin k)
    (W : ℕ) (v0 : ℤ) (d e : Fin k → ℕ) (q : ℕ) (N : ℕ) (a₀ : ℤ)
    (hmem : ∀ p : ℤ, (p ≡ v0 + h m [ZMOD (W : ℤ)] ∧
        ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣ (p - (h m - h i))) ↔ p ≡ a₀ [ZMOD (q : ℤ)]) :
    sieveCount h m W v0 d e N = piShift N q a₀ (h m) := by
  unfold sieveCount piShift window
  apply Finset.sum_nbij' (i := fun n ↦ n + h m) (j := fun p ↦ p - h m)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hn1, hn2⟩, hpred⟩ := hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← hmem]
    exact ⟨hpred.1.add_right (h m), fun i ↦ by
      have := hpred.2 i
      rwa [(by ring : n + h m - (h m - h i) = n + h i)]⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hp1, hp2⟩, hpred⟩ := hp
    rw [← hmem] at hpred
    refine ⟨⟨by omega, by omega⟩, by simpa using hpred.1.sub_right (h m), fun i ↦ ?_⟩
    have := hpred.2 i
    rwa [(by ring : p - (h m - h i) = (p - h m) + h i)] at this
  · intro n _
    simp
  · intro p _
    simp
  · intro n _
    simp

/-- Shifting the window by `s` changes the count in a fixed class mod `q` by at most `2|s|`. -/
theorem piShift_sub_zmodCount_le (N q : ℕ) (a s : ℤ) :
    |piShift N q a s - (ZMod.primeCountingIoc N (2 * N) (a : ZMod q) : ℝ)| ≤ 2 * |s| := by
  rw [← windowFilterSum_eq_zmodCount N q a]
  set P : ℤ → Prop := fun n ↦ n ≡ a [ZMOD (q : ℤ)] with hP
  set A : Finset ℤ := Finset.Ioc ((N : ℤ) + s) (2 * (N : ℤ) + s) with hA
  set B : Finset ℤ := window N with hB
  have hpiS : piShift N q a s = ∑ p ∈ A.filter P, chiP p := rfl
  rw [hpiS]
  set A' : Finset ℤ := A.filter P with hA'
  set B' : Finset ℤ := B.filter P with hB'
  have hdecompA : ∑ p ∈ A', chiP p = ∑ p ∈ A' ∩ B', chiP p + ∑ p ∈ A' \ B', chiP p :=
    (Finset.sum_inter_add_sum_sdiff _ _ _).symm
  have hdecompB : ∑ n ∈ B', chiP n = ∑ n ∈ B' ∩ A', chiP n + ∑ n ∈ B' \ A', chiP n :=
    (Finset.sum_inter_add_sum_sdiff _ _ _).symm
  have hinter : ∑ p ∈ A' ∩ B', chiP p = ∑ n ∈ B' ∩ A', chiP n := by rw [Finset.inter_comm]
  have hsub : ∑ p ∈ A', chiP p - ∑ n ∈ B', chiP n =
      ∑ p ∈ A' \ B', chiP p - ∑ n ∈ B' \ A', chiP n := by
    rw [hdecompA, hdecompB, hinter]; ring
  rw [hsub]
  have h1 : 0 ≤ ∑ p ∈ A' \ B', chiP p := Finset.sum_nonneg fun n _ ↦ chiP_nonneg n
  have h2 : 0 ≤ ∑ n ∈ B' \ A', chiP n := Finset.sum_nonneg fun n _ ↦ chiP_nonneg n
  have htri : |∑ p ∈ A' \ B', chiP p - ∑ n ∈ B' \ A', chiP n| ≤
      ∑ p ∈ A' \ B', chiP p + ∑ n ∈ B' \ A', chiP n := by
    rw [abs_le]; constructor <;> linarith
  refine htri.trans ?_
  have hcard : ∑ p ∈ A' \ B', chiP p + ∑ n ∈ B' \ A', chiP n ≤
      (#(A \ B) : ℝ) + (#(B \ A) : ℝ) := by
    have hcardA : ∑ p ∈ A' \ B', chiP p ≤ (#(A \ B) : ℝ) :=
      calc ∑ p ∈ A' \ B', chiP p
          ≤ ∑ p ∈ A' \ B', (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ chiP_le_one n
        _ = (#(A' \ B') : ℝ) := by simp
        _ ≤ (#(A \ B) : ℝ) := by
            refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
            simp only [hA', hB', Finset.mem_sdiff, Finset.mem_filter] at hx
            simpa only [Finset.mem_sdiff] using ⟨hx.1.1, fun hxB ↦ hx.2 ⟨hxB, hx.1.2⟩⟩
    have hcardB : ∑ n ∈ B' \ A', chiP n ≤ (#(B \ A) : ℝ) :=
      calc ∑ n ∈ B' \ A', chiP n
          ≤ ∑ n ∈ B' \ A', (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ chiP_le_one n
        _ = (#(B' \ A') : ℝ) := by simp
        _ ≤ (#(B \ A) : ℝ) := by
            refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
            simp only [hA', hB', Finset.mem_sdiff, Finset.mem_filter] at hx
            simpa only [Finset.mem_sdiff] using ⟨hx.1.1, fun hxA ↦ hx.2 ⟨hxA, hx.1.2⟩⟩
    exact add_le_add hcardA hcardB
  refine hcard.trans ?_
  have key : #(A \ B) + #(B \ A) ≤ 2 * s.natAbs := by
    have hAB : A \ B ⊆ Finset.Ioc (2 * (N : ℤ)) (2 * (N : ℤ) + s) ∪
        Finset.Ioc ((N : ℤ) + s) (N : ℤ) := by
      intro x hx
      rw [hA, hB, window] at hx
      simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hx
      simp only [Finset.mem_union, Finset.mem_Ioc]
      omega
    have hBA : B \ A ⊆ Finset.Ioc (2 * (N : ℤ) + s) (2 * (N : ℤ)) ∪
        Finset.Ioc (N : ℤ) ((N : ℤ) + s) := by
      intro x hx
      rw [hA, hB, window] at hx
      simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hx
      simp only [Finset.mem_union, Finset.mem_Ioc]
      omega
    have cAB := (Finset.card_le_card hAB).trans (Finset.card_union_le _ _)
    have cBA := (Finset.card_le_card hBA).trans (Finset.card_union_le _ _)
    rw [Int.card_Ioc, Int.card_Ioc] at cAB
    rw [Int.card_Ioc, Int.card_Ioc] at cBA
    omega
  calc (#(A \ B) : ℝ) + (#(B \ A) : ℝ)
      = ((#(A \ B) + #(B \ A) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 * s.natAbs : ℕ) : ℝ) := by exact_mod_cast key
    _ = 2 * |s| := by push_cast [Nat.cast_natAbs]; ring

/-- With the fixed admissible-tuple data `k ≥ 1`, shifts `h: Fin k → ℤ`, distinguished index `m`,
there is an absolute constant `C > 0` (depending only on `k`, `h`, `m` ) such that for every
choice of `W ≥ 1`, residue `v0`, Selberg-sieve indices `d, e` (`≥ 1`) and modulus
`q = W · ∏_i [d_i, e_i]` (`q: ℕ`), and every length parameter `N: ℕ`, under the hypotheses 1.
`d_m = e_m = 1`; 2. the `k+1` moduli `W, [d_1,e_1], …, [d_k,e_k]` are pairwise coprime; 3.
`q = W · ∏_i [d_i, e_i]`; 4. `gcd(v0 + h_i, W) = 1` for every `i`; 5.
`gcd(h_m - h_i, [d_i, e_i]) = 1` for every `i ≠ m`; we have
`| sieveCount - X_N / φ(q) | ≤ C · E(N, q)`, i.e. `sieveCount = X_N/φ(q) + O(E(N,q))` with the
implied constant absolute (independent of `N`, `q`, `W`, `d_i`, `e_i` ). -/

theorem lem_S2m_CRT {k : ℕ} (h : Fin k → ℤ) (m : Fin k) : ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℕ) (v0 : ℤ) (d e : Fin k → ℕ) (q : ℕ) (N : ℕ), 1 ≤ W →
        (∀ i, 1 ≤ d i) → (∀ i, 1 ≤ e i) →
        d m = 1 → e m = 1 →
        (∀ i, Nat.Coprime W (Nat.lcm (d i) (e i))) →
        (∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j))) →
        q = W * ∏ i, Nat.lcm (d i) (e i) →
        (∀ i, Int.gcd (v0 + h i) (W : ℤ) = 1) →
        (∀ i, i ≠ m → Int.gcd (h m - h i) ((Nat.lcm (d i) (e i) : ℤ)) = 1) →
        |sieveCount h m W v0 d e N - (primeCountingIoc N (2 * N) : ℝ) / (Nat.totient q)| ≤
          C * primeCountingIocError N (2 * N) q := by
  refine ⟨1 + 2 * |h m|, by positivity, ?_⟩
  intro W v0 d e q N hW hd he hdm hem hcopW hcopL hq hv0 hsupp
  have hq1 : 1 ≤ q := by
    have hP : 1 ≤ ∏ i, Nat.lcm (d i) (e i) := Finset.one_le_prod' fun i _ ↦
      Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (Nat.one_le_iff_ne_zero.mp (hd i))
        (Nat.one_le_iff_ne_zero.mp (he i)))
    rw [hq]
    simpa using Nat.mul_le_mul hW hP
  obtain ⟨a₀, ha₀cop, hmem⟩ := crt_construct h m W v0 d e q hdm hem hcopW hcopL hq hv0 hsupp
  have hbnd : |piShift N q a₀ (h m) - (ZMod.primeCountingIoc N (2 * N) (a₀ : ZMod q) : ℝ)| ≤
      2 * |h m| :=
    piShift_sub_zmodCount_le N q a₀ (h m)
  have hmain : |(ZMod.primeCountingIoc N (2 * N) (a₀ : ZMod q) : ℝ) -
      (primeCountingIoc N (2 * N) : ℝ) / (Nat.totient q)| ≤ primeCountingIocError N (2 * N) q - 1 :=
    iSup_bound N q hq1 a₀ ha₀cop
  have hE1 : (1 : ℝ) ≤ primeCountingIocError N (2 * N) q := one_le_primeCountingIocError N (2 * N) q
  rw [sieveCount_eq_piShift h m W v0 d e q N a₀ hmem]
  calc |piShift N q a₀ (h m) - (primeCountingIoc N (2 * N) : ℝ) / (Nat.totient q)|
      ≤ |piShift N q a₀ (h m) - (ZMod.primeCountingIoc N (2 * N) (a₀ : ZMod q) : ℝ)| +
          |(ZMod.primeCountingIoc N (2 * N) (a₀ : ZMod q) : ℝ) -
              (primeCountingIoc N (2 * N) : ℝ) / (Nat.totient q)| := abs_sub_le _ _ _
    _ ≤ 2 * |h m| + (primeCountingIocError N (2 * N) q - 1) := add_le_add hbnd hmain
    _ ≤ (1 + 2 * |h m|) * primeCountingIocError N (2 * N) q := by
        have hnn : (0 : ℝ) ≤ 2 * |h m| := by positivity
        nlinarith [hnn, hE1, mul_nonneg hnn (zero_le_one.trans hE1)]

end PrimeGaps

end
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta
theorem solution {k : ℕ} (h : Fin k → ℕ) (hm : StrictMono h) (δ θ ε : ℝ) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
      ∀ v : ZMod (W N), (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        |primeHits h N v m d e - expectedHits N d e| ≤
          C * (fun (N q : ℕ) => (1:ℝ) + ⨆ a : (ZMod q)ˣ,
        |((#{n ∈ Ioc N (2*N) | n.Prime ∧ ((n : ℕ) : ZMod q) = a.val}) : ℝ) -
          ((#{n ∈ Ioc N (2*N) | n.Prime}) : ℝ) / q.totient|) N (pairMod N d e) := by
  classical
  let H := fun i => (h i : ℤ)
  choose C hC hpair using fun m => lem_S2m_CRT H m
  obtain ⟨T, _, ht⟩ := lem_threshold_exists h
  have hc : 0 ≤ ∑ i, C i := sum_nonneg fun i _ => (hC i).le
  refine ⟨∑ i, C i,T,hc,?_⟩
  intro N hN v hv m d hd e he
  letI : NeZero (W N) := ⟨PrimeGaps.W_ne_zero⟩
  have prop (a : Fin k → ℕ) (ha : a ∈ primeDomain N δ θ ε m) :
      (∀ i, 0 < a i) ∧ (∏ i, a i).Coprime (W N) ∧ a m = 1 := by
    obtain ⟨ha, ha1⟩ := mem_filter.mp ha
    unfold PG246Weights.domain tuples at ha
    obtain ⟨ha, hca, _⟩ := mem_filter.mp ha
    exact ⟨fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i)).1, hca,ha1⟩
  obtain ⟨pd,cd,dm⟩ := prop d (mem_filter.mp hd).1
  obtain ⟨pe,ce,em⟩ := prop e he
  have big := lcm_prime_factor_large N d e cd ce
  have eq : primeHits h N v m d e = sieveCount H m (W N) v.val d e N := by
    unfold sieveCount chiP
    rw [sum_boole]
    unfold primeHits
    congr 1
    let A := (Ioc N (2*N)).filter (fun n : ℕ => (n : ZMod (W N)) = v ∧ (n + h m).Prime ∧
      ∀ i, Nat.lcm (d i) (e i) ∣ n + h i)
    let B := ((window N).filter (fun n => n ≡ (v.val : ℤ) [ZMOD (W N : ℤ)] ∧
      ∀ i, (Nat.lcm (d i) (e i) : ℤ) ∣ n + H i)).filter (fun n => 0 < n + H m ∧ (n + H m).natAbs.Prime)
    have iff (n : ℕ) : n ∈ A ↔ (n:ℤ) ∈ B := by
      have hv' : (n : ZMod (W N)) = v ↔ (n : ℤ) ≡ (v.val : ℤ) [ZMOD (W N : ℤ)] := by
        conv => lhs; rhs; rw [← ZMod.natCast_zmod_val v]
        rw [ZMod.natCast_eq_natCast_iff]
        simp only [Nat.ModEq, Int.ModEq, ← Int.natCast_mod, Int.natCast_inj]
      simp only [A, B, window, H, mem_filter, mem_Ioc, hv', ← Int.natCast_add, Int.natAbs_natCast]
      norm_cast
      grind
    change A.card = B.card
    refine card_bij (fun n _ => (n : ℤ)) (fun n hn => (iff n).mp hn)
      (fun a _ b _ hab => Int.natCast_inj.mp hab) ?_
    intro z hz
    have hz0 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    exact ⟨z.toNat, (iff z.toNat).mpr (by rw [heq]; exact hz), heq⟩
  rw [eq]
  let q := pairMod N d e
  change _ ≤ _ * Nat.primeCountingIocError N (2*N) q
  have hn := Nat.primeCountingIocError_nonneg N (2*N) q
  unfold expectedHits
  split
  · rename_i hp
    have hw : ∀ i, Nat.Coprime (W N) (Nat.lcm (d i) (e i)) := by
      intro i
      simpa [Function.onFun] using hp (show (0:Fin (k+1)) ≠ i.succ from (Fin.succ_ne_zero i).symm)
    have hl : ∀ i j, i ≠ j → Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := by
      intro i j hij
      simpa [Function.onFun] using hp (show i.succ ≠ j.succ from fun eq => hij (Fin.succ_injective _ eq))
    have hg : ∀ i, i ≠ m → Int.gcd (H m - H i) (Nat.lcm (d i) (e i) : ℤ) = 1 := by
      intro i hi
      by_contra hbad
      obtain ⟨p,hp',hpg⟩ := Nat.exists_prime_and_dvd hbad
      have hx := hpg.trans (Nat.gcd_dvd_left (H m - H i).natAbs (Nat.lcm (d i) (e i)))
      have hy := hpg.trans (Nat.gcd_dvd_right (H m - H i).natAbs (Nat.lcm (d i) (e i)))
      have hne : H m - H i ≠ 0 := sub_ne_zero.mpr fun hmi => hi.symm (hm.injective (Int.natCast_inj.mp hmi))
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hx
      have hle' : (p:ℝ) ≤ (|((h m : ℤ) - (h i : ℤ))| : ℝ) := by
        simpa [H,Nat.cast_natAbs] using (show (p:ℝ) ≤ ((H m - H i).natAbs:ℝ) by exact_mod_cast hle)
      exact (big i p hp' hy).not_ge (hle'.trans (ht N hN m i hi.symm))
    rw [← Nat.cast_primeCountingIoc (show N ≤ 2*N by omega)]
    exact (hpair m (W N) v.val d e q N W_pos pd pe dm em hw hl rfl hv hg).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => (hC i).le) (mem_univ m)) hn)
  · rename_i hp
    have hz := lem_noncoprime_branch h hm.injective N (W N) v.val d e rfl big (ht N hN) hp
    unfold Scount at hz
    unfold sieveCount window H
    rw [card_eq_zero.mp hz,sum_empty,sub_zero,abs_zero]
    exact mul_nonneg hc hn
