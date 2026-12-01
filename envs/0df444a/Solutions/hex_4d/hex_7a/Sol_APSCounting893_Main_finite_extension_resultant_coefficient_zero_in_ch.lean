-- Prove2me | solution 1 for APSCounting893.Main.finite_extension_resultant_coefficient_zero_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:48:21.69327+00:00
-- url     : https://prove2.me/submissions/8cb7d1b1-dca9-4af1-a6d9-496eaf5e8191

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_10.hex_5b.Thm_APSCounting893_Main_finite_extension_grid_coefficient_zero_in_ch
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_7c.hex_76.Thm_APSCounting893_Main_original_homogeneous_resultant_evaluation
import Theorems.hex_df.hex_df.Thm_ResultantVNP_lemma_2_2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def homogeneousResultantEvaluationSpec (G F d : Word → ℕ)
    (degree : Word × ℕ → ℕ) (mag sign den : Word × (ℕ × ℕ) → Word) (x : Word) (N : ℕ) : Prop:=
  ∀ U : Fin (N+1) → MvPolynomial (Fin (N+1)) ℚ,
    N+1 ≤ x.length →
    (∀ k,k ≤ N → 0 < degree (x,k)) →
    (∀ k,k ≤ N → degree (x,k) ≤ d x) →
    (∀ k,(U k).IsHomogeneous (degree (x,k.val))) →
    (∀ (k : Fin (N+1)) (t : Fin ((d x+2)^(N+1))),
      (if (F (sign (x,(k.val,t.val)))).testBit 0 then
        -(F (mag (x,(k.val,t.val))) : ℚ) else (F (mag (x,(k.val,t.val))) : ℚ))/
        (F (den (x,(k.val,t.val))) : ℚ)=
          (U k).coeff (Finsupp.equivFunOnFinite.symm
            (fun i=>t.val/(d x+2)^i.val%(d x+2)))) →
    rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
      homogeneousResultant (fun k : Fin (N+1)=>degree (x,k.val)) U
lemma homogeneous_resultant_evaluation_spec_transport (G F d : Word → ℕ)
    (degree : Word × ℕ → ℕ) (mag sign den : Word × (ℕ × ℕ) → Word) (x : Word)
    (N M : ℕ) (h : N=M) (hSpec : homogeneousResultantEvaluationSpec G F d degree mag sign den x N) :
    homogeneousResultantEvaluationSpec G F d degree mag sign den x M:=
  Eq.mp (congrArg (homogeneousResultantEvaluationSpec G F d degree mag sign den x) h) hSpec
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
end APSCounting893.Main
end Component_1

section Component_2
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode :
    ComputableTidilyInPolyTime (fun p : Word × List ℕ => formulaNodeCode p.1 p.2)
      (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def universalResultantSystem : ResultantVNP.ResultantSystem where
  res:=universalResultant
  spec:=by
    intro n d hn hd
    cases n with
    | zero => omega
    | succ n => exact Classical.epsilon_spec (normalized_resultant_foundation d hd).1

lemma universalResultant_homogeneous {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).IsHomogeneous (∑ i,∏ j ∈ Finset.univ.erase i,d j) :=
  (ResultantVNP.lemma_2_2 universalResultantSystem (by omega) d hd).2.2.1

lemma universalResultant_totalDegree_le {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).totalDegree ≤ ∑ i,∏ j ∈ Finset.univ.erase i,d j := by
  have hh:=universalResultant_homogeneous d hd
  exact hh.totalDegree_le

end APSCounting893.Main
end Component_4

section Component_5
namespace APSCounting893.Main
def AuxiliaryCoefficientDegree {K σ τ : Type} [CommRing K]
    (p : MvPolynomial σ (MvPolynomial τ K)) (D : ℕ) : Prop :=
  ∀ e,(p.coeff e).totalDegree ≤ D
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma totalDegree_eval₂_bounded_types {K L σ τ : Type} [CommRing K] [CommRing L] [Fintype σ]
    (f : K →+* L) (g : σ → MvPolynomial τ L) (D : ℕ)
    (hg : ∀ i,(g i).totalDegree ≤ D) (p : MvPolynomial σ K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D*p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp,Function.comp_apply,totalDegree_C,zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [←Finset.sum_mul]
  simpa [Finsupp.sum_fintype,Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

lemma homogeneousResultant_auxiliary_degree {K τ : Type} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) (MvPolynomial τ K)) (D : ℕ)
    (hG : ∀ i,AuxiliaryCoefficientDegree (G i) D) :
    (homogeneousResultant d G).totalDegree ≤ D*(∑ i,∏ j ∈ Finset.univ.erase i,d j) := by
  have hf : (Int.castRingHom (MvPolynomial τ K))=
      MvPolynomial.C.comp (Int.castRingHom K) := by ext z;simp
  unfold homogeneousResultant
  rw [hf]
  apply (totalDegree_eval₂_bounded_types (Int.castRingHom K)
    (fun v : ResultantVNP.CoeffVar d => (G v.1).coeff v.2.val) D
    (fun v => hG v.1 v.2.val) (universalResultant d)).trans
  exact Nat.mul_le_mul_left D (universalResultant_totalDegree_le d hd)

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma finite_extension_resultant_coefficient_zero_in_ch_proof
    (k : ℕ) (F N D B : Word → ℕ) (degree : Word × ℕ → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z, (F z).bits.length ≤ 2^polyBound c h z.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ (x : Word) (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        ∀ U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) (MvPolynomial (Fin (k+1)) ℤ),
          N x+1 ≤ x.length → k+1 ≤ x.length → 0 < B x →
          (∀ i, i ≤ N x → 0 < degree (x,i)) →
          (∀ i, i ≤ N x → degree (x,i) ≤ D x) →
          (∀ i, (U i).IsHomogeneous (degree (x,i.val))) →
          (∃ H : ℕ, (∀ i e, ((U i).coeff e).totalDegree ≤ H) ∧
            H * (∑ i : Fin (N x+1),
              ∏ q ∈ Finset.univ.erase i, degree (x,q.val)) < B x) →
          (∀ (a : Fin ((B x)^(k+1)+1)) (i : Fin (N x+1))
              (t : Fin ((D x+2)^(N x+1))),
            rationalNodeValue F (source (frame x++a.val.bits,(i.val,t.val))) =
              MvPolynomial.eval (fun v : Fin (k+1) =>
                ((a.val : ℚ)+1)^((B x)^v.val))
                (MvPolynomial.map (Int.castRingHom ℚ)
                  ((U i).coeff (Finsupp.equivFunOnFinite.symm
                    (fun v : Fin (N x+1) => t.val/(D x+2)^v.val%(D x+2)))))) →
          ∀ t : ℕ,
            (L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (MvPolynomial.map
                ((AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
                (MvPolynomial.optionEquivRight ℤ (Fin k)
                  (MvPolynomial.rename (_root_.finSuccEquiv k)
                    (homogeneousResultant (fun i : Fin (N x+1) => degree (x,i.val)) U)))).coeff
                  (Finsupp.equivFunOnFinite.symm
                    (fun i : Fin k => t/(B x)^i.val%B x)) = 0) := by
  let Ny : Word → ℕ := N ∘ unframe
  let Dy : Word → ℕ := D ∘ unframe
  let degreeY : Word × ℕ → ℕ := fun q => degree (unframe q.1,q.2)
  have hDegreeY : ComputableTidilyInPolyTime degreeY (encPair encBits encNat) encNat :=
    hDegree.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat))
  obtain ⟨G,C,E,hG,hGH,hGP,hCarry,hValue⟩ :=
    original_homogeneous_resultant_evaluation F Ny Dy degreeY
      (fun q => rationalNodeMagnitude (source q)) (fun q => rationalNodeSign (source q))
      (fun q => rationalNodeDenominator (source q)) j c h hBits hHeight
      (hN.comp ComputableTidilyInPolyTime.unframe)
      (hD.comp ComputableTidilyInPolyTime.unframe) hDegreeY
      (native_rationalNodeMagnitude.comp hSource) (native_rationalNodeSign.comp hSource)
      (native_rationalNodeDenominator.comp hSource) (fun x i t => hPositive _)
  let V : Word × ℕ → Word := fun q => formulaNodeCode (frame q.1++q.2.bits) []
  have hWork : ComputableTidilyInPolyTime (fun q : Word × ℕ => frame q.1++q.2.bits)
      (encPair encBits encNat) encBits :=
    bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
  have hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits :=
    native_formulaNodeCode.comp (hWork.prod (const ([] : List ℕ)))
  obtain ⟨L,hL,hTest⟩ := finite_extension_grid_coefficient_zero_in_ch k G V B
    (j+442512) C E hG hGH hGP hV hB
  refine ⟨L,hL,?_⟩
  intro x p hp f hf hfD U hLen hKL hBP hPos hBound hHom hCoeffDegree hInput t
  let R := homogeneousResultant (fun i : Fin (N x+1) => degree (x,i.val)) U
  have hSupport : ∀ e ∈ R.support, ∀ i, e i < B x := by
    obtain ⟨H,hH,hHB⟩ := hCoeffDegree
    have hRD : R.totalDegree < B x :=
      (homogeneousResultant_auxiliary_degree _ (fun i => hPos i.val (by omega)) U H hH).trans_lt hHB
    intro e he i
    exact ((le_degreeOf_of_mem_support i he).trans (degreeOf_le_totalDegree R i)).trans_lt hRD
  have hGrid : ∀ a : Fin ((B x)^(k+1)+1), rationalNodeValue G (V (x,a.val)) =
      MvPolynomial.eval (fun i : Fin (k+1) => ((a.val : ℚ)+1)^((B x)^i.val))
        (MvPolynomial.map (Int.castRingHom ℚ) R) := by
    intro a
    let y := frame x++a.val.bits
    let theta : MvPolynomial (Fin (k+1)) ℤ →+* ℚ :=
      (MvPolynomial.eval (fun i : Fin (k+1) => ((a.val : ℚ)+1)^((B x)^i.val))).comp
        (MvPolynomial.map (Int.castRingHom ℚ))
    have hNY : Ny y = N x := by simp [Ny,y]
    have hDY : Dy y = D x := by simp [Dy,y]
    have hDYi (i : ℕ) : degreeY (y,i) = degree (x,i) := by simp [degreeY,y]
    have hSpec : homogeneousResultantEvaluationSpec G F Dy degreeY
        (fun q => rationalNodeMagnitude (source q)) (fun q => rationalNodeSign (source q))
        (fun q => rationalNodeDenominator (source q)) y (Ny y) := hValue y
    have hActual := homogeneous_resultant_evaluation_spec_transport G F Dy degreeY
      (fun q => rationalNodeMagnitude (source q)) (fun q => rationalNodeSign (source q))
      (fun q => rationalNodeDenominator (source q)) y (Ny y) (N x) hNY hSpec
    have hResult := hActual (fun i => MvPolynomial.map theta (U i))
      (by simp only [y,List.length_append,length_frame];omega)
      (by intro i hi; rw [hDYi]; exact hPos i hi)
      (by intro i hi; rw [hDYi,hDY]; exact hBound i hi)
      (by intro i; rw [hDYi]; exact (hHom i).map theta)
      (by
        intro i b
        change rationalNodeValue F (source (y,(i.val,b.val))) = _
        rw [MvPolynomial.coeff_map]
        change rationalNodeValue F (source (y,(i.val,b.val))) =
          theta ((U i).coeff _)
        have hb : b.val < (D x+2)^(N x+1) := by simpa only [hDY] using b.isLt
        have hIn := hInput a i ⟨b.val,hb⟩
        dsimp only [y,theta,RingHom.comp_apply]
        rw [hIn]
        congr 3
        apply congrArg Finsupp.equivFunOnFinite.symm
        funext v
        simp only [Dy,Function.comp_apply,unframe_frame_append])
    have hDegrees : (fun i : Fin (N x+1) => degreeY (y,i.val)) =
        (fun i : Fin (N x+1) => degree (x,i.val)) := funext (fun i => hDYi i.val)
    rw [hDegrees] at hResult
    change rationalNodeValue G (encPair encBits (encList encNat) (y,[])) = _
    rw [hResult, ← resultant_map_any_ring theta]
    rfl
  exact hTest x p hp f hf hfD R hKL hBP hSupport hGrid t
end APSCounting893.Main
end Component_7

open APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM
theorem solution
    (k : ℕ) (F N D B : Word → ℕ) (degree : Word × ℕ → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z, (F z).bits.length ≤ 2^polyBound c h z.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ (x : Word) (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        ∀ U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) (MvPolynomial (Fin (k+1)) ℤ),
          N x+1 ≤ x.length → k+1 ≤ x.length → 0 < B x →
          (∀ i, i ≤ N x → 0 < degree (x,i)) →
          (∀ i, i ≤ N x → degree (x,i) ≤ D x) →
          (∀ i, (U i).IsHomogeneous (degree (x,i.val))) →
          (∃ H : ℕ, (∀ i e, ((U i).coeff e).totalDegree ≤ H) ∧
            H * (∑ i : Fin (N x+1),
              ∏ q ∈ Finset.univ.erase i, degree (x,q.val)) < B x) →
          (∀ (a : Fin ((B x)^(k+1)+1)) (i : Fin (N x+1))
              (t : Fin ((D x+2)^(N x+1))),
            rationalNodeValue F (source (frame x++a.val.bits,(i.val,t.val))) =
              MvPolynomial.eval (fun v : Fin (k+1) =>
                ((a.val : ℚ)+1)^((B x)^v.val))
                (MvPolynomial.map (Int.castRingHom ℚ)
                  ((U i).coeff (Finsupp.equivFunOnFinite.symm
                    (fun v : Fin (N x+1) => t.val/(D x+2)^v.val%(D x+2)))))) →
          ∀ t : ℕ,
            (L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (MvPolynomial.map
                ((AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
                (MvPolynomial.optionEquivRight ℤ (Fin k)
                  (MvPolynomial.rename (_root_.finSuccEquiv k)
                    (homogeneousResultant (fun i : Fin (N x+1) => degree (x,i.val)) U)))).coeff
                  (Finsupp.equivFunOnFinite.symm
                    (fun i : Fin k => t/(B x)^i.val%B x)) = 0) := by
  exact finite_extension_resultant_coefficient_zero_in_ch_proof k F N D B degree source j c h hBits hHeight hPositive hN hD hB hDegree hSource

