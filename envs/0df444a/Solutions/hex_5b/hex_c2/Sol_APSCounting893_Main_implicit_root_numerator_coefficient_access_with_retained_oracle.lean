-- Prove2me | solution 1 for APSCounting893.Main.implicit_root_numerator_coefficient_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:29:05.550593+00:00
-- url     : https://prove2.me/submissions/4b9c3f97-2260-4542-87ed-758bff8e4a83

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Theorems.hex_90.hex_c3.Thm_APSCounting893_Main_implicit_root_numerator_degree
import Theorems.hex_e0.hex_b2.Thm_APSCounting893_Main_independent_grid_implicit_root_numerator_evaluation_with_retained_oracle
import Theorems.hex_d6.hex_41.Thm_APSCounting893_Main_multivariate_coefficient_access_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def implicitNumeratorGridBound (n d N : Word → ℕ) (x : Word) : ℕ :=
  2+2*N x*(d x+1)+n x*d x
lemma native_implicitNumeratorGridBound (n d N : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitNumeratorGridBound n d N) encBits encNat :=
  binary_add' (binary_add' (const 2)
    (binary_mul' (binary_mul' (const 2) hN) (binary_add' hd (const 1)))) (binary_mul' hn hd)
def numeratorCoefficientGridNode (q : Word × ℕ) : Word :=
  formulaNodeCode (frame q.1++q.2.bits) []
lemma native_numeratorCoefficientGridNode :
    ComputableTidilyInPolyTime numeratorCoefficientGridNode (encPair encBits encNat) encBits := by
  have hw:=bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
    (natBits.comp (snd encBits encNat))
  exact native_formulaNodeCode.comp (hw.prod (const (encMid:=encList encNat) []))
lemma implicit_root_numerator_coefficient_access_with_retained_oracle_proof
    (F n d N I E : Word → ℕ) (b : Word × ℕ → ℕ)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+89899) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 47 true++x)=F x) ∧
      ∀ (x : Word) (P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ)
        (i : Fin (n x)) (e : Fin (n x+1) →₀ ℕ),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(P k).totalDegree ≤ d x+1) →
        (∑ k : Fin (n x),b (x,k.val)) ≤ 2*N x →
        (∀ k,e k < implicitNumeratorGridBound n d N x) →
        E x=(∑ k : Fin (n x+1),e k*(implicitNumeratorGridBound n d N x)^k.val) →
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
        rationalNodeValue G (formulaNodeCode x [])=R.coeff e := by
  let W:=implicitNumeratorGridBound n d N
  have hW:=native_implicitNumeratorGridBound n d N hn hd hN
  let n' : Word → ℕ:=fun y=>n (unframe y)
  let B' : Word → ℕ:=fun y=>d (unframe y)+2
  let W' : Word → ℕ:=fun y=>W (unframe y)
  let a' : Word → ℕ:=fun y=>ofBits (dropFrame y)+1
  let I' : Word → ℕ:=fun y=>I (unframe y)
  let b' : Word × ℕ → ℕ:=fun q=>b (unframe q.1,q.2)
  let coeff' : Word × (ℕ × ℕ) → Word:=fun q=>coeff (unframe q.1,q.2)
  have hb' : ComputableTidilyInPolyTime b' (encPair encBits encNat) encNat :=
    hb.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat))
  have hc' : ComputableTidilyInPolyTime coeff' (encPair encBits (encPair encNat encNat)) encBits :=
    hCoeff.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits (encPair encNat encNat))).prod
      (snd encBits (encPair encNat encNat)))
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hNumerator⟩:=
    independent_grid_implicit_root_numerator_evaluation_with_retained_oracle F n' B' W' a' I' b' coeff'
      j c h hBits hHeight hPositive (hn.comp ComputableTidilyInPolyTime.unframe)
      (binary_add' (hd.comp ComputableTidilyInPolyTime.unframe) (const 2))
      (hW.comp ComputableTidilyInPolyTime.unframe)
      (binary_add' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 1))
      (hI.comp ComputableTidilyInPolyTime.unframe) hb' hc'
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hGValue⟩:=
    multivariate_coefficient_access_with_retained_oracle J numeratorCoefficientGridNode
      (fun x=>n x+1) W E (j+79948) cj dj hJ hJHeight hJPos
      native_numeratorCoefficientGridNode (binary_add' hn (const 1)) hW hE
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+79948+9951=j+89899:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 41 true++x)).trans (hJCarry x)
  · intro x P i e hLength hIndex hDegree hWeight he hEIndex hCoeffs
    dsimp only
    let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
    let R:=MvPolynomial.X i.succ*
      (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
    have hR:=implicit_root_numerator_degree P i (fun k=>b (x,k.val)) (d x) (N x) hDegree hWeight
    change R.totalDegree ≤ 1+2*N x*(d x+1)+n x*d x ∧
      ∀ a∈R.support,∀ k,a k < W x at hR
    have hSupport (k : Fin (n x)) : ∀ a∈(P k).support,∀ l,a l < d x+2 := by
      intro a ha l
      have hl:=(MvPolynomial.le_degreeOf_of_mem_support l ha).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ l).trans (hDegree k))
      omega
    apply hGValue x R e hLength (by dsimp only [W,implicitNumeratorGridBound];omega) hR.2 he hEIndex
    intro a
    let y:=frame x++a.val.bits
    have hRoot : unframe y=x:=unframe_frame_append _ _
    let Spec (root : Word) : Prop :=
      ∀ (P : Fin (n root) → MvPolynomial (Fin (n root+1)) ℚ) (i : Fin (n root)),
        n root+1 ≤ y.length → 0 < d root+2 → I root=i.val →
        (∀ k,∀ a∈(P k).support,∀ l,a l < d root+2) →
        (∀ (k : Fin (n root)) (t : Fin ((d root+2)^(n root+1))),
          rationalNodeValue F (coeff (root,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d root+2)^l.val%(d root+2)))) →
        let Delta:=(Matrix.of (fun k l : Fin (n root)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n root),(P k-MvPolynomial.X k.succ)^(b (root,k.val)))*Delta
        rationalNodeValue J (formulaNodeCode y [])=
          MvPolynomial.eval (fun l : Fin (n root+1)=>(a' y : ℚ)^((W root)^l.val)) R
    have hSpec : Spec (unframe y):=hNumerator y
    have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
    have hyLength : n x+1 ≤ y.length := by
      apply hLength.trans
      simp only [y,List.length_append,length_frame]
      omega
    have hActual:=hDecoded P i hyLength (by omega) hIndex hSupport hCoeffs
    have hBase : a' y=a.val+1 := by
      simp only [a',y,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    change rationalNodeValue J (formulaNodeCode y [])=_
    simpa only [hBase,Nat.cast_add,Nat.cast_one] using hActual
end APSCounting893.Main
end Component_1

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n d N I E : Word → ℕ) (b : Word × ℕ → ℕ)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+89899) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 47 true++x)=F x) ∧
      ∀ (x : Word) (P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ)
        (i : Fin (n x)) (e : Fin (n x+1) →₀ ℕ),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(P k).totalDegree ≤ d x+1) →
        (∑ k : Fin (n x),b (x,k.val)) ≤ 2*N x →
        (∀ k,e k < (2+2*N x*(d x+1)+n x*d x)) →
        E x=(∑ k : Fin (n x+1),e k*((2+2*N x*(d x+1)+n x*d x))^k.val) →
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=R.coeff e := by
  exact implicit_root_numerator_coefficient_access_with_retained_oracle_proof F n d N I E b coeff j c h hBits hHeight hPositive hn hd hN hI hE hb hCoeff
