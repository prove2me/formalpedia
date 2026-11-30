-- Prove2me | solution 1 for APSCounting893.Main.sampled_resultant_grid_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:34:36.841142+00:00
-- url     : https://prove2.me/submissions/af184fe7-4b82-4b2e-aa4f-36773343778b

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_e0.hex_5b.Thm_APSCounting893_Main_native_sampled_degree_metadata
import Theorems.hex_7c.hex_76.Thm_APSCounting893_Main_original_homogeneous_resultant_evaluation
import Theorems.hex_b3.hex_e0.Thm_APSCounting893_Main_sampled_resultant_coefficient_formula
import Theorems.hex_49.hex_44.Thm_APSCounting893_Main_sampled_resultant_specialized_system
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
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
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
lemma sampled_resultant_grid_evaluation_proof (K : Word → ℕ)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (node : Word → Word),
      AtCHLevel 487915 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (a : ℕ),
        rationalNodeValue G (node (frame (encodeSample I theta)++a.bits))=
          MvPolynomial.eval (fun i : Fin 4=>((a+1 : ℕ) : ℚ)^((K (encodeSample I theta))^i.val))
            (rationalSampledResultant I theta) := by
  obtain ⟨F,c,d,source,hFBits,hFHeight,hFPositive,hSource,hSourceValue⟩:=
    sampled_resultant_coefficient_formula K hK
  obtain ⟨n,bound,degree,hn,hBound,hDegree,hMetadata⟩:=native_sampled_degree_metadata
  let N : Word → ℕ:=fun y=>n (unframe y)+(n (unframe y)+1)
  let boundY : Word → ℕ:=bound ∘ unframe
  let degreeY : Word × ℕ → ℕ:=fun q=>degree (unframe q.1,q.2)
  have hnY:=hn.comp ComputableTidilyInPolyTime.unframe
  have hN : ComputableTidilyInPolyTime N encBits encNat:=binary_add' hnY (binary_add' hnY (const 1))
  have hDegreeY : ComputableTidilyInPolyTime degreeY (encPair encBits encNat) encNat:=
    hDegree.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat))
  obtain ⟨G,C,E,hGBits,hGHeight,hGPositive,hRetain,hValue⟩:=
    original_homogeneous_resultant_evaluation F N boundY degreeY
      (fun q=>rationalNodeMagnitude (source q)) (fun q=>rationalNodeSign (source q))
      (fun q=>rationalNodeDenominator (source q)) 45403 c d hFBits hFHeight hN
      (hBound.comp ComputableTidilyInPolyTime.unframe) hDegreeY
      (native_rationalNodeMagnitude.comp hSource) (native_rationalNodeSign.comp hSource)
      (native_rationalNodeDenominator.comp hSource) (fun y k t=>hFPositive (source (y,(k,t))))
  let node : Word → Word:=fun y=>formulaNodeCode y []
  have hNode : ComputableTidilyInPolyTime node encBits encBits:=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  refine ⟨G,C,E,node,hGBits,hGHeight,hGPositive,hNode,?_⟩
  intro I theta a
  let x:=encodeSample I theta
  let y:=frame x++a.bits
  let v : Fin 4 → ℚ:=fun i=>((a+1 : ℕ) : ℚ)^((K x)^i.val)
  let s:=rationalSampleCoordinates I theta
  let U : Fin (I.n+(I.n+1)+1) → MvPolynomial (Fin (I.n+(I.n+1)+1)) ℚ:=fun k=>
    MvPolynomial.map (MvPolynomial.eval v)
      (Fin.lastCases (auxiliaryHForm s.2.2)
        (auxiliaryPerturbedEquation
          (fun j=>circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
          s.1 s.2.1 I.homogenizingDegrees) k)
  obtain ⟨hnActual,hBoundActual,hLength,hDegrees,hLastDegree⟩:=hMetadata I theta
  have hNY : N y=I.n+(I.n+1):=by
    dsimp only [N,y]
    rw [unframe_frame_append,hnActual]
  have hBoundY : boundY y=2^(I.C.gates.length+1):=by
    dsimp only [boundY,Function.comp_apply,y]
    rw [unframe_frame_append,hBoundActual]
  have hDegreeActual (k : Fin (I.n+(I.n+1)+1)) :
      degreeY (y,k.val)=Fin.lastCases 2 I.homogenizingDegrees k:=by
    change degree (unframe y,k.val)=_
    rw [show unframe y=x from unframe_frame_append x a.bits]
    refine Fin.lastCases ?_ (fun j=>?_) k
    · simpa only [Fin.val_last,Fin.lastCases_last] using hLastDegree
    · simpa only [Fin.val_castSucc,Fin.lastCases_castSucc] using hDegrees j
  have hSystem:=sampled_resultant_specialized_system I theta v
  dsimp only at hSystem
  have hSpec : homogeneousResultantEvaluationSpec G F boundY degreeY
      (fun q=>rationalNodeMagnitude (source q)) (fun q=>rationalNodeSign (source q))
      (fun q=>rationalNodeDenominator (source q)) y (N y):=hValue y
  have hActual:=homogeneous_resultant_evaluation_spec_transport G F boundY degreeY
    (fun q=>rationalNodeMagnitude (source q)) (fun q=>rationalNodeSign (source q))
    (fun q=>rationalNodeDenominator (source q)) y (N y) (I.n+(I.n+1)) hNY hSpec
  change I.n+(I.n+1)+1 ≤ x.length at hLength
  have hU:=hActual U (by simp only [y,List.length_append,length_frame];omega)
    (by intro k hk;rw [hDegreeActual ⟨k,by omega⟩];exact (hSystem.1 ⟨k,by omega⟩).2.1)
    (by intro k hk;rw [hDegreeActual ⟨k,by omega⟩,hBoundY];exact (hSystem.1 ⟨k,by omega⟩).2.2)
    (by intro k;rw [hDegreeActual k];exact (hSystem.1 k).1)
    (by
      intro k t
      change rationalNodeValue F (source (y,(k.val,t.val)))=_
      have hCoef:=hSourceValue I theta a k t.val
      dsimp only at hCoef
      rw [hCoef]
      congr 1
      apply congrArg Finsupp.equivFunOnFinite.symm
      funext i
      exact (congrArg (fun B : ℕ=>t.val/(B+2)^i.val%(B+2)) hBoundY).symm)
  have hDegreeFunction : (fun k : Fin (I.n+(I.n+1)+1)=>degreeY (y,k.val))=
      Fin.lastCases 2 I.homogenizingDegrees:=funext hDegreeActual
  rw [hDegreeFunction] at hU
  change rationalNodeValue G (encPair encBits (encList encNat) (y,[]))=_
  rw [hU]
  exact hSystem.2.symm
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (K : Word → ℕ)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (node : Word → Word),
      AtCHLevel 487915 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (a : ℕ),
        rationalNodeValue G (node (frame (encodeSample I theta)++a.bits))=
          MvPolynomial.eval (fun i : Fin 4=>((a+1 : ℕ) : ℚ)^((K (encodeSample I theta))^i.val))
            (rationalSampledResultant I theta) := by
  exact sampled_resultant_grid_evaluation_proof K hK
