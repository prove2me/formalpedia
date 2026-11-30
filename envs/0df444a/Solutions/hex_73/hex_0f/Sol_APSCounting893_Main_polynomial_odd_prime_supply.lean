-- Prove2me | solution 1 for APSCounting893.Main.polynomial_odd_prime_supply
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:03:53.953998+00:00
-- url     : https://prove2.me/submissions/b7910007-eb6b-4eec-a7d2-fdf4c6afdb4e

import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Chebyshev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace APSCounting893.Main

lemma modulus_grid_exponential_gap (B : ℕ) : 4*(B+1)+1 < 2^(3*B+4) := by
  induction B with
  | zero => norm_num
  | succ B ih =>
    have he : 3*(B+1)+4=(3*B+4)+3 := by omega
    rw [he,pow_add]
    norm_num at *
    nlinarith

lemma exists_small_nondivisor (a B : ℕ) (ha : 0< a) (hB : a<2^B) :
    ∃ m : ℕ,2≤ m ∧ m≤4*(B+1) ∧ ¬m∣ a := by
  by_contra hn
  push Not at hn
  let M:=4*(B+1)
  have hdiv : Nat.lcmUpto M ∣ a := by
    unfold Nat.lcmUpto
    apply Finset.lcm_dvd
    intro m hm
    have hmem:=Finset.mem_Icc.mp hm
    by_cases h1 : m=1
    · simp [h1]
    · exact hn m (by omega) hmem.2
  have hsmall : Nat.lcmUpto M < 2^B := (Nat.le_of_dvd ha hdiv).trans_lt hB
  have hlower:=Chebyshev.two_pow_le_mul_lcmUpto M
  have hupper : (M+1)*2^B<2^M := by
    have hh:=Nat.mul_lt_mul_of_pos_right (modulus_grid_exponential_gap B) (by positivity : 0<2^B)
    have he : (3*B+4)+B=M := by dsimp [M];omega
    simpa only [←pow_add,he] using hh
  have hh:=Nat.mul_lt_mul_of_pos_left hsmall (by omega : 0< M+1)
  omega

lemma exists_small_modulus_nonzero (z : ℤ) (B : ℕ) (hz : z≠0) (hB : z.natAbs<2^B) :
    ∃ m : ℕ,2≤ m ∧ m≤4*(B+1) ∧ (z : ZMod m)≠0 := by
  obtain ⟨m,hm,hM,hdiv⟩:=exists_small_nondivisor z.natAbs B (Int.natAbs_pos.mpr hz) hB
  refine ⟨m,hm,hM,?_⟩
  intro hzero
  have hd : (m : ℤ)∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z m).mp hzero
  exact hdiv (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main

lemma modular_witness_grid_le_power (B : ℕ) : 4*(B*(8*(B+1))+1) ≤ 2^(8*(B+1)) := by
  have hb : B+1≤2^(B+1) := (Nat.lt_two_pow_self (n:=B+1)).le
  calc
    4*(B*(8*(B+1))+1) ≤ 64*(B+1)^2 := by nlinarith
    _ ≤ 64*(2^(B+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = 2^(2*B+8) := by rw [←pow_mul,show (64 : ℕ)=2^6 from rfl,←pow_add];congr 1;ring
    _ ≤ 2^(8*(B+1)) := Nat.pow_le_pow_right (by omega) (by omega)

lemma dvd_power_of_prime_divisors {a m K : ℕ} (ha : a≠0) (hm : m≠0)
    (hsize : m≤2^K) (hdiv : ∀ p : ℕ,p.Prime → p∣ m → p∣ a) : m∣ a^K := by
  apply (Nat.factorization_prime_le_iff_dvd hm (pow_ne_zero K ha)).mp
  intro p hp
  by_cases hpm : p∣ m
  · have hpa:=hdiv p hp hpm
    have hapos : 1≤ a.factorization p := hp.factorization_pos_of_dvd ha hpa
    have hmp : m.factorization p≤ K :=
      Nat.factorization_le_of_le_pow (hsize.trans (Nat.pow_le_pow_left hp.two_le K))
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    nlinarith
  · simp only [Nat.factorization_eq_zero_of_not_dvd hpm]
    exact Nat.zero_le _

lemma exists_small_prime_not_dvd (a B : ℕ) (ha : 0< a) (hB : a<2^B) :
    ∃ p : ℕ,p.Prime ∧ p≤4*(B*(8*(B+1))+1) ∧ ¬p∣ a := by
  let K:=8*(B+1)
  have hK : 0< K := by dsimp [K];omega
  have hpow : a^K<2^(B*K) := by
    simpa only [←pow_mul] using Nat.pow_lt_pow_left hB hK.ne'
  obtain ⟨m,hm,hM,hndiv⟩:=exists_small_nondivisor (a^K) (B*K) (pow_pos ha _) hpow
  by_contra hn
  push Not at hn
  apply hndiv
  apply dvd_power_of_prime_divisors ha.ne' (by omega)
  · exact hM.trans (modular_witness_grid_le_power B)
  · intro p hp hpm
    exact hn p hp ((Nat.le_of_dvd (by omega : 0< m) hpm).trans hM)

lemma exists_small_prime_modulus_nonzero (z : ℤ) (B : ℕ) (hz : z≠0) (hB : z.natAbs<2^B) :
    ∃ p : ℕ,p.Prime ∧ p≤4*(B*(8*(B+1))+1) ∧ (z : ZMod p)≠0 := by
  obtain ⟨p,hp,hM,hdiv⟩:=exists_small_prime_not_dvd z.natAbs B (Int.natAbs_pos.mpr hz) hB
  refine ⟨p,hp,hM,?_⟩
  intro hzero
  have hd : (p : ℤ)∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzero
  exact hdiv (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd)

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

def crtPrimeBound (B : ℕ) : ℕ := 4*((B+1)*(8*((B+1)+1))+1)
def oddPrimeBasis (B : ℕ) : Finset ℕ :=
  (Finset.range (crtPrimeBound B+1)).filter (fun p => p.Prime ∧ p ≠ 2)

lemma oddPrimeBasis_mem {B p : ℕ} :
    p ∈ oddPrimeBasis B ↔ p < crtPrimeBound B+1 ∧ p.Prime ∧ p ≠ 2 := by
  simp [oddPrimeBasis]

lemma oddPrimeBasis_product_large (B : ℕ) :
    2^B ≤ ∏ p ∈ oddPrimeBasis B,p := by
  let M := ∏ p ∈ oddPrimeBasis B,p
  have hM : 0 < M := by
    apply Finset.prod_pos
    intro p hp
    exact ((oddPrimeBasis_mem.mp hp).2.1).pos
  by_contra hn
  have hsmall : 2*M < 2^(B+1) := by
    rw [pow_succ]
    omega
  obtain ⟨p,hp,hbound,hndiv⟩ := exists_small_prime_not_dvd (2*M) (B+1) (by positivity) hsmall
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hndiv (dvd_mul_right 2 M)
  have hmem : p ∈ oddPrimeBasis B := oddPrimeBasis_mem.mpr ⟨by simpa [crtPrimeBound] using Nat.lt_succ_of_le hbound,hp,hp2⟩
  have hpd : p ∣ M := Finset.dvd_prod_of_mem (fun i => i) hmem
  exact hndiv (dvd_mul_of_dvd_right hpd 2)

lemma oddPrimeBasis_pairwise_coprime (B : ℕ) :
    (oddPrimeBasis B : Set ℕ).Pairwise Nat.Coprime := by
  intro p hp q hq hne
  exact ((oddPrimeBasis_mem.mp hp).2.1).coprime_iff_not_dvd.mpr
    (fun hdiv => hne (((oddPrimeBasis_mem.mp hq).2.1).eq_one_or_self_of_dvd p hdiv |>.resolve_left
      (by have hpp := (oddPrimeBasis_mem.mp hp).2.1.two_le;omega)))

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

def primeSupplyExponent (k : ℕ) : ℕ := (k+10)^4
def primeSupplyBound (k : ℕ) : ℕ := crtPrimeBound (primeSupplyExponent k)

lemma primeSupplyBound_power_bound (k : ℕ) :
    primeSupplyBound k ≤ 2^(8*(k+13)) := by
  have ht : 1 ≤ (k+12)^4 := Nat.one_le_pow _ _ (by omega)
  have hh : (k+10)^4+2 ≤ 2*(k+12)^4 := by
    have hlt : (k+10)^4 < (k+12)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hb : k+12 ≤ 2^(k+12) := Nat.lt_two_pow_self.le
  calc
    primeSupplyBound k ≤ 64*((k+10)^4+2)^2 := by
      unfold primeSupplyBound primeSupplyExponent crtPrimeBound
      nlinarith [Nat.zero_le ((k+10)^4)]
    _ ≤ 256*(k+12)^8 := by nlinarith [Nat.pow_le_pow_left hh 2]
    _ ≤ 256*(2^(k+12))^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 8)
    _ = 2^(8*(k+13)) := by
      rw [←pow_mul,show (256 : ℕ)=2^8 from rfl,←pow_add]
      congr 1
      omega

lemma primeSupplyExponent_large (k : ℕ) :
    k*(8*(k+13)) < primeSupplyExponent k := by
  unfold primeSupplyExponent
  nlinarith [Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4)]

lemma odd_prime_supply (k : ℕ) :
    k ≤ oddPrimeCount (primeSupplyBound k) := by
  classical
  let H := primeSupplyExponent k
  let S := oddPrimeBasis H
  have hs : S.card=oddPrimeCount (primeSupplyBound k) := rfl
  have hp : 2^H ≤ ∏ p ∈ S,p := oddPrimeBasis_product_large H
  have hprod : (∏ p ∈ S,p) ≤ (primeSupplyBound k)^S.card := by
    apply Finset.prod_le_pow_card
    intro p hp
    have hh := (oddPrimeBasis_mem.mp hp).1
    change p ≤ crtPrimeBound (primeSupplyExponent k)
    change p < crtPrimeBound (primeSupplyExponent k)+1 at hh
    omega
  have hub : (∏ p ∈ S,p) ≤ 2^((8*(k+13))*S.card) := by
    apply hprod.trans
    simpa only [pow_mul] using
      Nat.pow_le_pow_left (primeSupplyBound_power_bound k) S.card
  have hc : H ≤ (8*(k+13))*S.card := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hp.trans hub)
  have hlarge := primeSupplyExponent_large k
  rw [←hs]
  change primeSupplyExponent k ≤ _ at hc
  nlinarith

end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution (k : ℕ) :
    k ≤ oddPrimeCount (4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))  := by
  simpa only [primeSupplyBound,primeSupplyExponent,crtPrimeBound] using odd_prime_supply k
