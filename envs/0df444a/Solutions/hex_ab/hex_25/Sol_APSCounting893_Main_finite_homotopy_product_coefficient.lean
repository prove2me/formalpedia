-- Prove2me | solution 1 for APSCounting893.Main.finite_homotopy_product_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:20:39.57542+00:00
-- url     : https://prove2.me/submissions/9eefa340-1f88-4409-9c61-06df72988a9a

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Theorems.hex_a9.hex_d9.Thm_APSCounting893_Main_finite_homotopy_product_degree
import Theorems.hex_54.hex_78.Thm_APSCounting893_Main_finite_homotopy_product_evaluation
import Theorems.hex_e6.hex_6c.Thm_APSCounting893_Main_native_finite_homotopy_metadata
import Theorems.hex_24.hex_8e.Thm_APSCounting893_Main_univariate_coefficient_access_with_retained_oracle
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
lemma finite_homotopy_product_coefficient_proof
    (F N K q : Word → ℕ) (degree : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+27711) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        b.natDegree ≤ 1 →
        (∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) → (f k t).natDegree ≤ K x) →
        (∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue F (base y)=b.eval ((v : ℚ)+1) ∧
          ∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) →
            rationalNodeValue F (factor (y,(k,t)))=(f k t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
          ∏ k∈Finset.range (N x),
            (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
              (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=P.coeff (q x) := by
  obtain ⟨count,suffix,exponent,D,E,hCount,hSuffix,hExponent,hD,hE,hBound,hMetadata⟩:=
    native_finite_homotopy_metadata N K degree hN hK hDegree
  let count' : Word × ℕ → ℕ:=fun p=>count (unframe p.1,p.2)
  let suffix' : Word × ℕ → ℕ:=fun p=>suffix (unframe p.1,p.2)
  have hRowNative (r : Word × ℕ → ℕ)
      (hr : ComputableTidilyInPolyTime r (encPair encBits encNat) encNat) :
      ComputableTidilyInPolyTime (fun p : Word × ℕ=>r (unframe p.1,p.2))
        (encPair encBits encNat) encNat :=
    hr.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat))
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hProduct⟩:=
    finite_homotopy_product_evaluation F (fun y=>N (unframe y)) (fun y=>exponent (unframe y))
      count' suffix' base factor j c h hBits hHeight hPositive
      (hN.comp ComputableTidilyInPolyTime.unframe) (hExponent.comp ComputableTidilyInPolyTime.unframe)
      (hRowNative count hCount) (hRowNative suffix hSuffix) hBase hFactor
  let V : Word × ℕ → Word:=fun p=>formulaNodeCode (frame p.1++p.2.bits) []
  have hWord : ComputableTidilyInPolyTime (fun p : Word × ℕ=>frame p.1++p.2.bits)
      (encPair encBits encNat) encBits :=
    bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
  have hNode : ComputableTidilyInPolyTime (fun w : Word=>formulaNodeCode w []) encBits encBits:=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  have hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits:=hNode.comp hWord
  obtain ⟨G,C,B,hG,hGHeight,hGPos,hGCarry,hCoefficient⟩:=
    univariate_coefficient_access_with_retained_oracle J V E q (j+17760) cj dj
      hJ hJHeight hJPos hV hE hq
  refine ⟨G,C,B,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+17760+9951=j+27711:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 6 true++x)).trans (hJCarry x)
  · intro x b f hLength hDegrees hBaseDegree hFactorDegree hPackets
    dsimp only
    let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
      ∏ k∈Finset.range (N x),
        (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
          (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
    obtain ⟨hTotal,hExponentValue,hCountValue,hSuffixValue⟩:=hMetadata x hLength
    have hPDegree : P.natDegree ≤ E x := by
      rw [hBound x,hTotal]
      exact finite_homotopy_product_degree (fun k=>degree (x,k)) (N x) (K x) b
        (fun k t=>f k t.val) hDegrees hBaseDegree (fun k hk t=>hFactorDegree k hk t.val t.isLt)
    apply hCoefficient x P hPDegree
    intro v
    let y:=frame x++v.val.bits
    let a : ℚ:=(v.val : ℚ)+1
    have hRoot : unframe y=x:=unframe_frame_append _ _
    let Spec (root : Word) : Prop :=
      rationalNodeValue J (encPair encBits (encList encNat) (y,[]))=
        rationalNodeValue F (base y)^(exponent root)*
          ∏ k : Fin (N root),
            (∏ t : Fin (count (root,k.val)),rationalNodeValue F (factor (y,(k.val,t.val))))^
              (suffix (root,k.val))
    have hSpec : Spec (unframe y):=hProduct y
    have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
    obtain ⟨hBasePacket,hFactorPacket⟩:=hPackets v.val
    change rationalNodeValue J (encPair encBits (encList encNat) (y,[]))=P.eval a
    change rationalNodeValue F (base y)=b.eval a at hBasePacket
    rw [hDecoded,hBasePacket,hExponentValue]
    have hRows :
        (∏ k : Fin (N x),
          (∏ t : Fin (count (x,k.val)),rationalNodeValue F (factor (y,(k.val,t.val))))^
            (suffix (x,k.val)))=
        ∏ k : Fin (N x),
          (∏ t : Fin (∏ i : Fin (k.val+1),degree (x,i.val)),(f k.val t.val).eval a)^
            (∏ l∈Finset.Ico (k.val+2) (N x+1),degree (x,l)) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [hSuffixValue k.val]
      apply congrArg (fun z : ℚ=>z^(∏ l∈Finset.Ico (k.val+2) (N x+1),degree (x,l)))
      have hCard:=hCountValue k.val k.isLt
      apply Fintype.prod_equiv (finCongr hCard)
      intro t
      have ht : t.val < (∏ i : Fin (k.val+1),degree (x,i.val)) := by
        have hh:=t.isLt
        omega
      exact hFactorPacket k.val k.isLt t.val ht
    rw [hRows,Fin.prod_univ_eq_prod_range
      (fun k=>(∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),(f k t.val).eval a)^
        (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))) (N x)]
    simp only [P,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_prod]
end APSCounting893.Main
end Component_1

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N K q : Word → ℕ) (degree : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+27711) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        b.natDegree ≤ 1 →
        (∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) → (f k t).natDegree ≤ K x) →
        (∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue F (base y)=b.eval ((v : ℚ)+1) ∧
          ∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) →
            rationalNodeValue F (factor (y,(k,t)))=(f k t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
          ∏ k∈Finset.range (N x),
            (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
              (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=P.coeff (q x) := by
  exact finite_homotopy_product_coefficient_proof F N K q degree base factor j c h hBits hHeight hPositive hN hK hq hDegree hBase hFactor
