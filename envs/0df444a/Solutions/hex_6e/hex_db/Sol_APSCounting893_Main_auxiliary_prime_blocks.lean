-- Prove2me | solution 1 for APSCounting893.Main.auxiliary_prime_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:30:33.661266+00:00
-- url     : https://prove2.me/submissions/d101a7cb-795b-44a0-b6d9-cb3aac41bb88

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
import Mathlib.Data.Nat.GCD.BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
def crtPrimeBound (B : ℕ) : ℕ := 4*((B+1)*(8*((B+1)+1))+1)
def primeSupplyExponent (k : ℕ) : ℕ := (k+10)^4
def primeSupplyBound (k : ℕ) : ℕ := crtPrimeBound (primeSupplyExponent k)

lemma oddPrimeCount_mono {p q : ℕ} (h : p ≤ q) :
    oddPrimeCount p ≤ oddPrimeCount q := by
  unfold oddPrimeCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))


end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main



lemma prime_rank_injective (P : ℕ → ℕ)
    (hP : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : P a=P b) : a=b := by
  have hh := congrArg oddPrimeCount he
  rwa [hP a ha,hP b hb] at hh

lemma prime_rank_above_bound (P : ℕ → ℕ)
    (hP : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    (B r : ℕ) (hr : oddPrimeCount B < r) : B < P r := by
  by_contra hn
  have hm := oddPrimeCount_mono (by omega : P r ≤ B)
  rw [hP r (by omega)] at hm
  omega

lemma auxiliaryPrimeBlock_large (P : ℕ → ℕ)
    (hP : ∀ k : ℕ,0 < k → (P k).Prime) (offset B i : ℕ) :
    2^B < auxiliaryPrimeBlock P offset (B+1) i := by
  have hh : (2 : ℕ)^(B+1) ≤ auxiliaryPrimeBlock P offset (B+1) i := by
    unfold auxiliaryPrimeBlock
    have hs := Finset.prod_le_prod' (s:=Finset.univ) (f:=fun _ : Fin (B+1) => 2)
      (g:=fun j => P (offset+i*(B+1)+j.val+1))
      (fun j hj => (hP _ (by omega)).two_le)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hs
  exact (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B)).trans_le hh

lemma auxiliaryPrimeBlock_coprime (P : ℕ → ℕ)
    (hPrime : ∀ k : ℕ,0 < k → (P k).Prime)
    (hRank : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    (offset width i j : ℕ) (hw : 0 < width) (hne : i≠j) :
    (auxiliaryPrimeBlock P offset width i).Coprime
      (auxiliaryPrimeBlock P offset width j) := by
  unfold auxiliaryPrimeBlock
  apply Nat.Coprime.prod_left
  intro a ha
  apply Nat.Coprime.prod_right
  intro b hb
  have hp := hPrime (offset+i*width+a.val+1) (by omega)
  have hq := hPrime (offset+j*width+b.val+1) (by omega)
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have he : P (offset+i*width+a.val+1)=P (offset+j*width+b.val+1) :=
    (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hp.ne_one
  have hr := prime_rank_injective P hRank (by omega) (by omega) he
  have heq : i*width+a.val=j*width+b.val := by omega
  have hdiv := congrArg (fun n : ℕ => n/width) heq
  rw [Nat.mul_comm i width,Nat.mul_comm j width,
    Nat.mul_add_div hw,Nat.mul_add_div hw,
    Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt b.isLt] at hdiv
  exact hne (by simpa using hdiv)

lemma auxiliaryPrimeBlock_coprime_small (P : ℕ → ℕ)
    (hPrime : ∀ k : ℕ,0 < k → (P k).Prime)
    (hRank : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    (M offset width i : ℕ) (hM : 0 < M) (hOffset : oddPrimeCount M ≤ offset) :
    M.Coprime (auxiliaryPrimeBlock P offset width i) := by
  unfold auxiliaryPrimeBlock
  apply Nat.Coprime.prod_right
  intro j hj
  have hp := hPrime (offset+i*width+j.val+1) (by omega)
  have hlarge := prime_rank_above_bound P hRank M (offset+i*width+j.val+1) (by omega)
  exact (hp.coprime_iff_not_dvd.mpr (fun hd => by
    have hh := Nat.le_of_dvd hM hd
    omega)).symm

lemma primeSupplyBound_mono {a b : ℕ} (h : a ≤ b) :
    primeSupplyBound a ≤ primeSupplyBound b := by
  unfold primeSupplyBound primeSupplyExponent crtPrimeBound
  gcongr

lemma auxiliaryPrimeBlock_upper (P : ℕ → ℕ)
    (hP : ∀ k : ℕ,0 < k → P k ≤ primeSupplyBound k) (offset width i : ℕ) :
    auxiliaryPrimeBlock P offset width i ≤
      (primeSupplyBound (offset+(i+1)*width))^width := by
  unfold auxiliaryPrimeBlock
  have hb (j : Fin width) (hj : j ∈ Finset.univ) :
      P (offset+i*width+j.val+1) ≤ primeSupplyBound (offset+(i+1)*width) := by
    apply (hP _ (by omega)).trans
    apply primeSupplyBound_mono
    have hjlt := j.isLt
    nlinarith
  simpa only [Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_pow_card Finset.univ (fun j : Fin width => P (offset+i*width+j.val+1))
      (primeSupplyBound (offset+(i+1)*width)) hb


end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main

lemma auxiliary_prime_blocks_proof (P : ℕ → ℕ)
    (hPrime : ∀ k : ℕ,0 < k → (P k).Prime)
    (hRank : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k : ℕ,0 < k →
      P k ≤ 4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (offset B maxModulus : ℕ) (hOffset : oddPrimeCount maxModulus ≤ offset) :
    (∀ i : ℕ,2^B < auxiliaryPrimeBlock P offset (B+1) i) ∧
    (∀ i j : ℕ,i≠j →
      (auxiliaryPrimeBlock P offset (B+1) i).Coprime
        (auxiliaryPrimeBlock P offset (B+1) j)) ∧
    (∀ m : ℕ,0 < m → m ≤ maxModulus → ∀ i : ℕ,
      m.Coprime (auxiliaryPrimeBlock P offset (B+1) i)) ∧
    (∀ i : ℕ,auxiliaryPrimeBlock P offset (B+1) i ≤
      (4*(((offset+(i+1)*(B+1)+10)^4+1)*
        (8*((offset+(i+1)*(B+1)+10)^4+2))+1))^(B+1)) := by
  refine ⟨auxiliaryPrimeBlock_large P hPrime offset B,?_,?_,?_⟩
  · intro i j hne
    exact auxiliaryPrimeBlock_coprime P hPrime hRank offset (B+1) i j (by omega) hne
  · intro m hm hmb i
    exact auxiliaryPrimeBlock_coprime_small P hPrime hRank m offset (B+1) i hm
      ((oddPrimeCount_mono hmb).trans hOffset)
  · intro i
    have hU : ∀ k : ℕ,0 < k → P k ≤ primeSupplyBound k := by
      simpa only [primeSupplyBound,primeSupplyExponent,crtPrimeBound] using hUpper
    simpa only [primeSupplyBound,primeSupplyExponent,crtPrimeBound] using
      auxiliaryPrimeBlock_upper P hU offset (B+1) i

end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution (P : ℕ → ℕ)
    (hPrime : ∀ k : ℕ,0 < k → (P k).Prime)
    (hRank : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k : ℕ,0 < k →
      P k ≤ 4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (offset B maxModulus : ℕ) (hOffset : oddPrimeCount maxModulus ≤ offset) :
    (∀ i : ℕ,2^B < auxiliaryPrimeBlock P offset (B+1) i) ∧
    (∀ i j : ℕ,i≠j →
      (auxiliaryPrimeBlock P offset (B+1) i).Coprime
        (auxiliaryPrimeBlock P offset (B+1) j)) ∧
    (∀ m : ℕ,0 < m → m ≤ maxModulus → ∀ i : ℕ,
      m.Coprime (auxiliaryPrimeBlock P offset (B+1) i)) ∧
    (∀ i : ℕ,auxiliaryPrimeBlock P offset (B+1) i ≤
      (4*(((offset+(i+1)*(B+1)+10)^4+1)*
        (8*((offset+(i+1)*(B+1)+10)^4+2))+1))^(B+1)) := by
  exact auxiliary_prime_blocks_proof P hPrime hRank hUpper offset B maxModulus hOffset
