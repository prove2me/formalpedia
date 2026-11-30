-- Prove2me | solution 1 for APSCounting893.Main.canonical_normalized_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:37:20.955789+00:00
-- url     : https://prove2.me/submissions/be36de08-26c0-4ded-8cf6-ea19088d2c74

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Theorems.hex_ca.hex_d0.Thm_APSCounting893_Main_canonical_normalization_packets
import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
import Theorems.hex_67.hex_b2.Thm_APSCounting893_Main_normalized_homotopy_coefficient_access_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma canonical_normalized_coefficient_proof
    (F m T I d E : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+180668) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 85 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (i : Fin (m x+1)) (e : Fin (m x+2) →₀ ℕ),
        I x=i.val →
        (∀ k,(V k).totalDegree ≤ d x) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ k,e k < d x+2) →
        E x=∑ k : Fin (m x+2),e k*(d x+2)^k.val →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        let H : Fin (m x+1) → MvPolynomial (Fin (m x+1)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (J⁻¹ a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          (flattenPolynomialParameter (Q i)).coeff e := by
  obtain ⟨J,inverse,initial,target,time,cj,dj,hJ,hJHeight,hJPos,hJCarry,
      hInverse,hInitial,hTarget,hTime,hPackets⟩:=
    canonical_normalization_packets F m T I d degree coeffMag coeffSign coeffDen j c h
      hBits hHeight hm hT hI hd hDegree hCoeffMag hCoeffSign hCoeffDen hCoeffPositive
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    normalized_homotopy_coefficient_access_with_retained_oracle J (fun x=>m x+1) d E
      inverse initial target time (j+144079) cj dj hJ hJHeight hJPos
      (binary_add' hm (const 1)) hd hE hInverse hInitial hTarget hTime
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+144079+36589=j+180668:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 71 true++x)).trans (hJCarry x)
  · intro x hLength hPositiveDegrees hDegrees hTuple V i e hIValue hV hCoefficients he hEValue
    dsimp only
    let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
    let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
      ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
    let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
    let B : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
      MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
    have hA : ∀ k,(A k).card ≤ d x := by
      intro k
      exact ((degree_initial_sets_properties (fun l=>degree (x,l))).1 k.val).le.trans (hDegrees k)
    have hSupport : ∀ k a,a∈(V k).support → ∀ l,a l < d x+2 := by
      intro k a ha l
      have hh:=(MvPolynomial.le_degreeOf_of_mem_support l ha).trans
        ((MvPolynomial.degreeOf_le_totalDegree (V k) l).trans (hV k))
      omega
    have hPack:=hPackets x (by omega) hPositiveDegrees hTuple V i hIValue hSupport hCoefficients
    apply hValue x A V r B⁻¹ i e hLength hA hV he hEValue
    intro a
    exact hPack a.val
end APSCounting893.Main
end Component_2

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m T I d E : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+180668) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 85 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (i : Fin (m x+1)) (e : Fin (m x+2) →₀ ℕ),
        I x=i.val →
        (∀ k,(V k).totalDegree ≤ d x) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ k,e k < d x+2) →
        E x=∑ k : Fin (m x+2),e k*(d x+2)^k.val →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        let H : Fin (m x+1) → MvPolynomial (Fin (m x+1)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (J⁻¹ a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun k : Fin (m x+1)=>MvPolynomial.X k.succ) (Q i)).coeff e := by
  exact canonical_normalized_coefficient_proof F m T I d E degree coeffMag coeffSign coeffDen j c h hBits hHeight hm hT hI hd hE hDegree hCoeffMag hCoeffSign hCoeffDen hCoeffPositive
