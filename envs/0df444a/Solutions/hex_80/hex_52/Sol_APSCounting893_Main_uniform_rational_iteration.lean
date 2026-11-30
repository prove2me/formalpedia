-- Prove2me | solution 1 for APSCounting893.Main.uniform_rational_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:12:18.592843+00:00
-- url     : https://prove2.me/submissions/b60a1855-4237-4374-b9ef-bc81b313773e

import Theorems.hex_f2.hex_46.Thm_APSCounting893_Main_uniform_rational_layer
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_rational_iteration_proof (F tag N : Word → ℕ) (child : Word × ℕ → Word) (D j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hDen : RationalNodeDenominatorsPositive F)
    (hTag : ComputableTidilyInPolyTime tag encBits encNat)
    (hCount : ComputableTidilyInPolyTime N encBits encNat)
    (hChild : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+4439*D) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧ RationalNodeDenominatorsPositive G ∧
      (∀ u,rationalNodeValue G u=rationalNodeIterate F tag N child D u) ∧
      (∀ x,G (List.replicate D true++x)=F x) := by
  induction D with
  | zero =>
    exact ⟨F,c,d,by simpa only [Nat.mul_zero,Nat.add_zero] using hbits,hF,hDen,fun _ => rfl,fun _ => rfl⟩
  | succ D ih =>
    obtain ⟨P,Cp,Ep,hP,hPheight,hPden,hPvalue,hPcarry⟩ := ih
    obtain ⟨G,C,E,hG,hGheight,hGcarry,hGden,hGvalue⟩ := uniform_rational_layer P tag N child
      (j+4439*D) Cp Ep hP hPheight hPden hTag hCount hChild
    refine ⟨G,C,E,?_,hGheight,hGden,?_,?_⟩
    · simpa only [Nat.mul_succ,Nat.add_assoc] using hG
    · intro u
      have hFun : rationalNodeValue P=rationalNodeIterate F tag N child D := funext hPvalue
      change rationalNodeValue G u=rationalNodeLayer (rationalNodeIterate F tag N child D) tag N child u
      rw [hGvalue,hFun]
    · intro x
      simp only [List.replicate_succ,List.cons_append,hGcarry,hPcarry]
end APSCounting893.Main
end Component_0

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (F tag N : Word → ℕ) (child : Word × ℕ → Word) (D j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hDen : RationalNodeDenominatorsPositive F)
    (hTag : ComputableTidilyInPolyTime tag encBits encNat)
    (hCount : ComputableTidilyInPolyTime N encBits encNat)
    (hChild : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+4439*D) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧ RationalNodeDenominatorsPositive G ∧
      (∀ u,rationalNodeValue G u=rationalNodeIterate F tag N child D u) ∧
      (∀ x,G (List.replicate D true++x)=F x) := by
  exact uniform_rational_iteration_proof F tag N child D j c d hbits hF hDen hTag hCount hChild
