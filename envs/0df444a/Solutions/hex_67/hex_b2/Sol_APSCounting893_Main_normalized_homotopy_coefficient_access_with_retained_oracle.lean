-- Prove2me | solution 1 for APSCounting893.Main.normalized_homotopy_coefficient_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:10:49.74384+00:00
-- url     : https://prove2.me/submissions/56a3d708-4af5-4c6e-b6a6-dbdd30b35adb

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Theorems.hex_ae.hex_89.Thm_APSCounting893_Main_initial_normalized_homotopy_joint_degree
import Theorems.hex_d6.hex_41.Thm_APSCounting893_Main_multivariate_coefficient_access_with_retained_oracle
import Theorems.hex_dd.hex_cc.Thm_APSCounting893_Main_normalized_homotopy_evaluation_with_retained_oracle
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
lemma polynomialAtParameter_eval_point {R : Type} [CommRing R] {n : ℕ}
    (t : R) (z : Fin n → R) (p : Polynomial R) :
    MvPolynomial.eval (Fin.cases t z) (polynomialAtParameter n p)=Polynomial.eval t p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simpa only [map_add,Polynomial.eval_add] using congrArg₂ (·+·) hp hq
  | monomial k a=>
    simp [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
lemma flattenPolynomialParameter_eval_point {R : Type} [CommRing R] {n : ℕ}
    (t : R) (z : Fin n → R) (p : MvPolynomial (Fin n) (Polynomial R)) :
    MvPolynomial.eval (Fin.cases t z) (flattenPolynomialParameter p)=
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) z p := by
  induction p using MvPolynomial.induction_on with
  | C a=>
    simpa only [flattenPolynomialParameter,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂_C,
      Polynomial.coe_evalRingHom] using polynomialAtParameter_eval_point t z a
  | add p q hp hq=>
    simpa only [flattenPolynomialParameter,map_add,MvPolynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simpa [flattenPolynomialParameter,map_mul] using congrArg (fun a=>a*z j) hp
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def normalizedGridNode (q : Word × ℕ) : Word :=
  formulaNodeCode (frame q.1++q.2.bits) []
lemma native_normalizedGridNode :
    ComputableTidilyInPolyTime normalizedGridNode (encPair encBits encNat) encBits := by
  have hWord:=bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
    (natBits.comp (snd encBits encNat))
  exact native_formulaNodeCode.comp (hWord.prod (const (encMid:=encList encNat) []))
lemma normalized_homotopy_coefficient_access_with_retained_oracle_proof
    (F n d E : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word)
    (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits)
    (hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits)
    (hTime : ComputableTidilyInPolyTime time encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+36589) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 14 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (n x) → Finset ℚ)
        (V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (B : Matrix (Fin (n x)) (Fin (n x)) ℚ)
        (i : Fin (n x)) (e : Fin (n x+1) →₀ ℕ),
        n x+1 ≤ x.length →
        (∀ k,(A k).card ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,e k < d x+2) →
        E x=(∑ k : Fin (n x+1),e k*(d x+2)^k.val) →
        (∀ a : Fin ((d x+2)^(n x+1)+1),
          let y:=frame x++a.val.bits
          let t:=(a.val : ℚ)+1
          let z : Fin (n x) → ℚ:=fun k=>t^((d x+2)^(k.val+1))
          (∀ k : Fin (n x),rationalNodeValue F (inverse (y,k.val))=B i k) ∧
          (∀ k : Fin (n x),rationalNodeValue F (initial (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (initialAffineSystemEquation (A k))) ∧
          (∀ k : Fin (n x),rationalNodeValue F (target (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (V k)) ∧
          rationalNodeValue F (time y)=t) →
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue G (formulaNodeCode x [])=
          (flattenPolynomialParameter (Q i)).coeff e := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPositive,hJCarry,hJValue⟩:=
    normalized_homotopy_evaluation_with_retained_oracle F (fun y=>n (unframe y))
      inverse initial target time j c h hBits hHeight hPositive
      (hn.comp ComputableTidilyInPolyTime.unframe) hInverse hInitial hTarget hTime
  obtain ⟨G,C,D,hG,hGHeight,hGPositive,hGCarry,hGValue⟩:=
    multivariate_coefficient_access_with_retained_oracle J normalizedGridNode
      (fun x=>n x+1) (fun x=>d x+2) E (j+26638) cj dj hJ hJHeight hJPositive
      native_normalizedGridNode (binary_add' hn (const 1)) (binary_add' hd (const 2)) hE
  refine ⟨G,C,D,?_,hGHeight,hGPositive,?_,?_⟩
  · have hLevel : j+26638+9951=j+36589:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 8 true++x)).trans (hJCarry x)
  · intro x A V r B i e hLength hA hV he hEIndex hPackets
    dsimp only
    let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
      (1-MvPolynomial.C Polynomial.X)*
          MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
    let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    let P:=flattenPolynomialParameter (Q i)
    have hDegree:=initial_normalized_homotopy_joint_degree A V r B i (d x) hA hV
    change P.totalDegree ≤ d x+1 ∧ ∀ a∈P.support,∀ k,a k < d x+2 at hDegree
    apply hGValue x P e hLength (by omega) hDegree.2 he hEIndex
    intro a
    let y:=frame x++a.val.bits
    let t:=(a.val : ℚ)+1
    let z : Fin (n x) → ℚ:=fun k=>t^((d x+2)^(k.val+1))
    have hRoot : unframe y=x:=unframe_frame_append _ _
    have hPoint : (Fin.cases t z : Fin (n x+1) → ℚ)=
        (fun k=>((a.val : ℚ)+1)^((d x+2)^k.val)) := by
      funext k
      refine Fin.cases ?_ (fun l=>?_) k
      · simp [t]
      · rfl
    change rationalNodeValue J (formulaNodeCode y [])=MvPolynomial.eval _ P
    rw [←hPoint,flattenPolynomialParameter_eval_point]
    let Spec (root : Word) : Prop :=
      ∀ (U V : Fin (n root) → MvPolynomial (Fin (n root)) ℚ)
        (r z : Fin (n root) → ℚ) (B : Matrix (Fin (n root)) (Fin (n root)) ℚ)
        (i : Fin (n root)) (t : ℚ),
        (∀ k : Fin (n root),rationalNodeValue F (inverse (y,k.val))=B i k) →
        (∀ k : Fin (n root),rationalNodeValue F (initial (y,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (U k)) →
        (∀ k : Fin (n root),rationalNodeValue F (target (y,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (V k)) →
        rationalNodeValue F (time y)=t →
        let H : Fin (n root) → MvPolynomial (Fin (n root)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue J (formulaNodeCode y [])=
          MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (Q i)
    have hSpec : Spec (unframe y):=hJValue y
    have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
    obtain ⟨hInv,hInit,hTar,hT⟩:=hPackets a
    exact hDecoded (fun k=>initialAffineSystemEquation (A k)) V r z B i t
      hInv hInit hTar hT
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n d E : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word)
    (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits)
    (hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits)
    (hTime : ComputableTidilyInPolyTime time encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+36589) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 14 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (n x) → Finset ℚ)
        (V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (B : Matrix (Fin (n x)) (Fin (n x)) ℚ)
        (i : Fin (n x)) (e : Fin (n x+1) →₀ ℕ),
        n x+1 ≤ x.length →
        (∀ k,(A k).card ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,e k < d x+2) →
        E x=(∑ k : Fin (n x+1),e k*(d x+2)^k.val) →
        (∀ a : Fin ((d x+2)^(n x+1)+1),
          let y:=frame x++a.val.bits
          let t:=(a.val : ℚ)+1
          let z : Fin (n x) → ℚ:=fun k=>t^((d x+2)^(k.val+1))
          (∀ k : Fin (n x),rationalNodeValue F (inverse (y,k.val))=B i k) ∧
          (∀ k : Fin (n x),rationalNodeValue F (initial (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (initialAffineSystemEquation (A k))) ∧
          (∀ k : Fin (n x),rationalNodeValue F (target (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (V k)) ∧
          rationalNodeValue F (time y)=t) →
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun k : Fin (n x)=>MvPolynomial.X k.succ) (Q i)).coeff e := by
  exact normalized_homotopy_coefficient_access_with_retained_oracle_proof F n d E inverse initial target time j c h hBits hHeight hPositive hn hd hE hInverse hInitial hTarget hTime
