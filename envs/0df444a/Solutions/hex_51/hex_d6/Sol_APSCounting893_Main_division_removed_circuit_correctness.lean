-- Prove2me | solution 1 for APSCounting893.Main.division_removed_circuit_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T12:06:03.640321+00:00
-- url     : https://prove2.me/submissions/c12a0d4c-1b53-4300-8ab3-3cc92323d273

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_de.hex_d1.Def_APSCounting893_Main_CommonDenominatorCircuitBuilder
import Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Theorems.hex_2c.hex_f5.Thm_APSCounting893_Main_common_denominator_aps
import Theorems.hex_71.hex_40.Thm_APSCounting893_Main_common_denominator_circuit_correctness
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def gateListPolynomials (P : CoefficientPresentation) {n : ℕ}
    (gs : List (ArithmeticGate n)) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  gs.foldl (polynomialCircuitStep P) (some [])
lemma gate_list_append_value {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (g : ArithmeticGate n)
    (values : List (MvPolynomial (Fin n) P.Field)) (v : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hGate : polynomialGateValue P values g=some v) :
    gateListPolynomials P (gs++[g])=some (values++[v]) := by
  simp only [gateListPolynomials,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
  rw [hRun]
  simp [polynomialCircuitStep,hGate]
lemma gate_list_append_mul {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.mul a b])=some (values++[x*y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_add {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.add a b])=some (values++[x+y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_constant {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (cs : List ℚ) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.constant cs])=some (values++[MvPolynomial.C (P.scalar cs)]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma gate_list_append_variable {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (i : Fin n) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.variable i])=some (values++[MvPolynomial.X i]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma prefix_get_some {α : Type} {xs ys : List α} (h : xs <+: ys)
    {i : ℕ} {v : α} (hi : xs[i]?=some v) : ys[i]?=some v := by
  obtain ⟨tail,rfl⟩ := h
  have hBound : i < xs.length := List.getElem?_eq_some_iff.mp hi |>.1
  rw [List.getElem?_append_left hBound]
  exact hi
lemma append_lookup_last {α : Type} (xs : List α) (v : α) :
    (xs++[v])[xs.length]?=some v := by simp
lemma valid_circuit_of_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (outputs : List ℕ)
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values)
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hScalar : ∀ g∈gs, match g with | .constant cs => P.ValidScalar cs | _ => True)
    (hOutput : ∀ o∈outputs, ∃ v, values[o]?=some v) :
    ValidCircuit P ⟨gs,outputs⟩ := by
  classical
  have hFraction := polynomialCircuitValues_fraction P (⟨gs,outputs⟩ : ArithmeticCircuit n) hNoDiv
  change circuitValues P ⟨gs,outputs⟩=(gateListPolynomials P gs).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  refine ⟨hScalar,_,hFraction,?_⟩
  intro o ho
  obtain ⟨v,hv⟩ := hOutput o ho
  exact ⟨_,v,by simpa only [List.getElem?_map,hv,Option.map_some],rfl⟩
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_gate_value_map_variables {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n) :
    polynomialGateValue P (prior.map (MvPolynomial.rename e)) (g.mapVariables e)=
      (polynomialGateValue P prior g).map (MvPolynomial.rename e) := by
  cases g with
  | «variable» i => simp [ArithmeticGate.mapVariables,polynomialGateValue]
  | constant cs => simp [ArithmeticGate.mapVariables,polynomialGateValue]
  | div a b => rfl
  | add a b | sub a b | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [ArithmeticGate.mapVariables,polynomialGateValue,List.getElem?_map,ha,hb,
        map_add,map_sub,map_mul]
lemma polynomial_step_map_variables {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (prior : Option (List (MvPolynomial (Fin n) P.Field)))
    (g : ArithmeticGate n) :
    polynomialCircuitStep P (prior.map (List.map (MvPolynomial.rename e))) (g.mapVariables e)=
      (polynomialCircuitStep P prior g).map (List.map (MvPolynomial.rename e)) := by
  cases prior with
  | none => rfl
  | some values =>
    change (polynomialGateValue P (values.map (MvPolynomial.rename e)) (g.mapVariables e)).bind
      (fun value => some (values.map (MvPolynomial.rename e)++[value]))=_
    rw [polynomial_gate_value_map_variables]
    cases hValue : polynomialGateValue P values g <;> simp [polynomialCircuitStep,hValue]

lemma gate_list_map_variables {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (gs : List (ArithmeticGate n)) :
    gateListPolynomials P (gs.map (ArithmeticGate.mapVariables e))=
      (gateListPolynomials P gs).map (List.map (MvPolynomial.rename e)) := by
  have hFold (input : List (ArithmeticGate n)) (prior : Option (List (MvPolynomial (Fin n) P.Field))) :
      (input.map (ArithmeticGate.mapVariables e)).foldl (polynomialCircuitStep P)
        (prior.map (List.map (MvPolynomial.rename e)))=
        (input.foldl (polynomialCircuitStep P) prior).map (List.map (MvPolynomial.rename e)) := by
    induction input generalizing prior with
    | nil => rfl
    | cons g input ih =>
      simp only [List.map_cons,List.foldl_cons,polynomial_step_map_variables]
      exact ih _
  exact hFold gs (some [])
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma compile_scale_outputs_prefix {n : ℕ} (u : ℕ) (outputs : List ℕ) (gs : List (ArithmeticGate n)) :
    gs <+: (compileScaleOutputs u outputs gs).1 := by
  induction outputs generalizing gs with
  | nil => exact List.prefix_refl _
  | cons o outputs ih => exact (List.prefix_append _ _).trans (ih _)
lemma compile_scale_outputs_gate_count {n : ℕ} (u : ℕ) (outputs : List ℕ) (gs : List (ArithmeticGate n)) :
    (compileScaleOutputs u outputs gs).1.length=gs.length+outputs.length := by
  induction outputs generalizing gs with
  | nil => simp [compileScaleOutputs]
  | cons o outputs ih =>
    have h := ih (gs++[.mul u o])
    simp only [List.length_append,List.length_singleton] at h
    change (compileScaleOutputs u outputs (gs++[.mul u o])).1.length=_
    simp only [List.length_cons]
    omega
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_presentation_degree_pos (P : CoefficientPresentation) : 0<P.degree := by
  cases P with
  | rational => exact Nat.zero_lt_one
  | number f hf => exact Irreducible.natDegree_pos hf
  | finite p hp f hf =>
    letI : Fact p.Prime := ⟨hp⟩
    exact Irreducible.natDegree_pos hf
lemma valid_scalar_one (P : CoefficientPresentation) : P.ValidScalar [1] := by
  refine ⟨by have h := coefficient_presentation_degree_pos P; simp only [List.length_singleton]; omega,?_⟩
  cases P with
  | rational => trivial
  | number f hf => trivial
  | finite p hp f hf =>
    intro q hq
    have hq1 : q=1 := List.mem_singleton.mp hq
    subst q
    simp only [Rat.den_one,Rat.num_one]
    exact ⟨trivial,by norm_num,by exact_mod_cast hp.one_lt⟩
lemma scalar_one (P : CoefficientPresentation) : P.scalar [1]=1 := by
  simp [CoefficientPresentation.scalar]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma division_removal_initial_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate (n+1)))
    (values : List (MvPolynomial (Fin (n+1)) P.Field))
    (q : ℕ) (Q : MvPolynomial (Fin (n+1)) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hQ : values[q]?=some Q) :
    gateListPolynomials P (gs++[.variable 0,.constant [1],.mul gs.length q,
      .sub (gs.length+2) (gs.length+1)]) =
      some (values++[MvPolynomial.X 0,1,MvPolynomial.X 0*Q,MvPolynomial.X 0*Q-1]) := by
  have hqBound := (List.getElem?_eq_some_iff.mp hQ).1
  have hqValue := (List.getElem?_eq_some_iff.mp hQ).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun,←hLen]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    hqBound,hqValue,scalar_one,List.append_assoc]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_scale_outputs_correct {n : ℕ} (P : CoefficientPresentation)
    (u : ℕ) (outputs : List ℕ) (polys : List (MvPolynomial (Fin n) P.Field))
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (U : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hU : values[u]?=some U)
    (hRel : List.Forall₂ (fun w p => values[w]?=some p) outputs polys) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileScaleOutputs u outputs gs).1=some out ∧
      values <+: out ∧ out.length=(compileScaleOutputs u outputs gs).1.length ∧
      List.Forall₂ (fun w p => out[w]?=some (U*p))
        (compileScaleOutputs u outputs gs).2 polys := by
  induction outputs generalizing polys gs values with
  | nil =>
    cases hRel
    exact ⟨values,hRun,List.prefix_refl _,hLen,List.Forall₂.nil⟩
  | cons o outputs ih =>
    cases polys with
    | nil => cases hRel
    | cons p polys =>
      cases hRel with
      | cons hHead hTail =>
          have hNext := gate_list_append_mul P gs values u o U p hRun hU hHead
          have hPrefix : values <+: values++[U*p] := List.prefix_append _ _
          have hNextLen : (values++[U*p]).length=(gs++[ArithmeticGate.mul u o]).length := by
            simp only [List.length_append,List.length_singleton,hLen]
          have hTail' : List.Forall₂ (fun w q => (values++[U*p])[w]?=some q) outputs polys :=
            hTail.imp (fun w q h => prefix_get_some hPrefix h)
          obtain ⟨out,hOut,hOutPrefix,hOutLen,hRelOut⟩ :=
            ih polys (gs++[.mul u o]) (values++[U*p]) hNext hNextLen
              (prefix_get_some hPrefix hU) hTail'
          refine ⟨out,hOut,hPrefix.trans hOutPrefix,hOutLen,?_⟩
          apply List.Forall₂.cons ?_ hRelOut
          apply prefix_get_some hOutPrefix
          rw [←hLen]
          exact append_lookup_last values _
lemma compile_scale_outputs_gate_predicate {n : ℕ}
    (Good : ArithmeticGate n → Prop) (hMul : ∀ a b,Good (.mul a b))
    (u : ℕ) (outputs : List ℕ) (gs : List (ArithmeticGate n))
    (hGs : ∀ g∈gs,Good g) :
    ∀ g∈(compileScaleOutputs u outputs gs).1,Good g := by
  induction outputs generalizing gs with
  | nil => exact hGs
  | cons o outputs ih =>
    apply ih
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact hGs g hg
    · have he : g=ArithmeticGate.mul u o := List.mem_singleton.mp hg
      simpa only [he] using hMul u o
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma with_denominator_variable_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (old : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (q : ℕ) (outputs : List ℕ) (Q : MvPolynomial (Fin n) P.Field)
    (polys : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P old=some values) (hLen : values.length=old.length)
    (hRelation : List.Forall₂ (fun w p => values[w]?=some p) (q::outputs) (Q::polys)) :
    let B : ArithmeticCircuit n := ⟨old,q::outputs⟩
    let U : MvPolynomial (Fin (n+1)) P.Field := MvPolynomial.X 0
    ∃ out : List (MvPolynomial (Fin (n+1)) P.Field),
      gateListPolynomials P B.withDenominatorVariable.gates=some out ∧
      values.map (MvPolynomial.rename Fin.succ) <+: out ∧
      out.length=B.withDenominatorVariable.gates.length ∧
      List.Forall₂ (fun w p => out[w]?=some p) B.withDenominatorVariable.outputs
        ((U*MvPolynomial.rename Fin.succ Q-1)::
          polys.map (fun p => U*MvPolynomial.rename Fin.succ p)) := by
  cases hRelation with
  | cons hQ hTail =>
    let gs := old.map (ArithmeticGate.mapVariables Fin.succ)
    let vs := values.map (MvPolynomial.rename Fin.succ)
    let Q' := MvPolynomial.rename Fin.succ Q
    let U : MvPolynomial (Fin (n+1)) P.Field := MvPolynomial.X 0
    let initial := gs++[ArithmeticGate.variable 0,.constant [1],.mul gs.length q,
      .sub (gs.length+2) (gs.length+1)]
    let iv := vs++[U,1,U*Q',U*Q'-1]
    have hMapped : gateListPolynomials P gs=some vs := by
      have he := gate_list_map_variables P Fin.succ old
      rw [hRun,Option.map_some] at he
      exact he
    have hMappedLen : vs.length=gs.length := by simp only [vs,gs,List.length_map,hLen]
    have hQMapped : vs[q]?=some Q' := by
      simp only [vs,List.getElem?_map,hQ,Option.map_some,Q']
    have hInitial : gateListPolynomials P initial=some iv :=
      division_removal_initial_polynomial_run P gs vs q Q' hMapped hMappedLen hQMapped
    have hInitialLen : iv.length=initial.length := by
      simp only [iv,initial,List.length_append,List.length_cons,List.length_nil,hMappedLen]
    have hPrefix : vs <+: iv := List.prefix_append _ _
    have hU : iv[gs.length]?=some U := by
      simp [iv,←hMappedLen,List.getElem?_append]
    have hConstraint : iv[gs.length+3]?=some (U*Q'-1) := by
      simp [iv,←hMappedLen,List.getElem?_append]
    have hTailRel : List.Forall₂ (fun w p => iv[w]?=some p) outputs
        (polys.map (MvPolynomial.rename Fin.succ)) := by
      rw [List.forall₂_map_right_iff]
      apply hTail.imp
      intro w p hp
      apply prefix_get_some hPrefix
      simp only [vs,List.getElem?_map,hp,Option.map_some]
    obtain ⟨out,hOut,hOutPrefix,hOutLen,hRel⟩ :=
      compile_scale_outputs_correct P gs.length outputs
        (polys.map (MvPolynomial.rename Fin.succ)) initial iv U hInitial hInitialLen hU hTailRel
    refine ⟨out,hOut,hPrefix.trans hOutPrefix,hOutLen,?_⟩
    change List.Forall₂ (fun (w : ℕ) (p : MvPolynomial (Fin (n+1)) P.Field) => out[w]?=some p)
      ((gs.length+3)::(compileScaleOutputs gs.length outputs initial).2)
      ((U*Q'-1)::polys.map (fun p => U*MvPolynomial.rename Fin.succ p))
    refine List.Forall₂.cons (prefix_get_some hOutPrefix hConstraint) ?_
    have hRel' : List.Forall₂ (fun (w : ℕ) (p : MvPolynomial (Fin (n+1)) P.Field) => out[w]?=some p)
        (compileScaleOutputs gs.length outputs initial).2
        ((polys.map (MvPolynomial.rename Fin.succ)).map (fun p => U*p)) :=
      List.forall₂_map_right_iff.mpr hRel
    simpa only [List.map_map,Function.comp_def] using hRel'
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma with_denominator_variable_gate_predicates {n : ℕ} (P : CoefficientPresentation)
    (B : ArithmeticCircuit n) (hValid : ValidCircuit P B)
    (hNoDiv : ∀ g∈B.gates,match g with | .div _ _ => False | _ => True) :
    (∀ g∈B.withDenominatorVariable.gates,
      match g with | .constant cs => P.ValidScalar cs | _ => True) ∧
    (∀ g∈B.withDenominatorVariable.gates,
      match g with | .div _ _ => False | _ => True) := by
  let gs := B.gates.map (ArithmeticGate.mapVariables Fin.succ)
  let initial := gs++[ArithmeticGate.variable 0,.constant [1],
    .mul gs.length (B.outputs.headD 0),.sub (gs.length+2) (gs.length+1)]
  let Good : ArithmeticGate (n+1) → Prop := fun g => match g with
    | .constant cs => P.ValidScalar cs
    | .div _ _ => False
    | _ => True
  have hOld : ∀ g∈gs,Good g := by
    intro g hg
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    cases h with
    | constant cs => exact hValid.1 _ hh
    | div a b => exact hNoDiv _ hh
    | «variable» _ | add _ _ | sub _ _ | mul _ _ => trivial
  have hInitial : ∀ g∈initial,Good g := by
    intro g hg
    simp only [initial,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with hg|hg
    · exact hOld _ hg
    · rcases hg with rfl|rfl|rfl|rfl
      · trivial
      · exact valid_scalar_one P
      · trivial
      · trivial
  have hGood : ∀ g∈B.withDenominatorVariable.gates,Good g :=
    compile_scale_outputs_gate_predicate Good (fun _ _ => trivial) gs.length
      B.outputs.tail initial hInitial
  constructor
  · intro g hg
    cases g with
    | constant cs => exact hGood _ hg
    | «variable» _ | div _ _ | add _ _ | sub _ _ | mul _ _ => trivial
  · intro g hg
    cases g with
    | div a b => exact hGood _ hg
    | «variable» _ | constant _ | add _ _ | sub _ _ | mul _ _ => trivial
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma circuit_polynomial_family_from_run {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (values polys : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P C.gates=some values)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hRelation : List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) C.outputs polys) :
    ∃ hCount : C.outputs.length=polys.length,
      ∀ j : Fin polys.length,
        circuitPolynomials P C (Fin.cast hCount.symm j)=polys[j] := by
  have hFraction := polynomialCircuitValues_fraction P C hNoDiv
  change circuitValues P C=(gateListPolynomials P C.gates).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  have hCount := hRelation.length_eq
  refine ⟨hCount,?_⟩
  intro j
  rw [circuitPolynomials_eq_of_polynomial_values P C values hFraction]
  have hj : j.val<C.outputs.length := by rw [hCount];exact j.isLt
  have hVal := hRelation.get hj j.isLt
  simp only [List.get_eq_getElem] at hVal
  change values[C.outputs[j.val]]?.getD 0=polys[j.val]
  rw [hVal]
  rfl
lemma circuit_outputs_exist_of_forall_two_values {α : Type} (values : List α)
    (outputs : List ℕ) (polys : List α)
    (hRel : List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) outputs polys) :
    ∀ w∈outputs,∃ p,values[w]?=some p := by
  intro w hw
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
  have hj : i<polys.length := by rw [←hRel.length_eq];exact hi
  exact ⟨_,by simpa only [List.get_eq_getElem,he] using hRel.get hi hj⟩
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma with_denominator_variable_realization {n : ℕ} (P : CoefficientPresentation)
    (old : List (ArithmeticGate n)) (q : ℕ) (outputs : List ℕ)
    (Q : MvPolynomial (Fin n) P.Field) (polys : List (MvPolynomial (Fin n) P.Field))
    (values : List (MvPolynomial (Fin n) P.Field))
    (hValid : ValidCircuit P (⟨old,q::outputs⟩ : ArithmeticCircuit n))
    (hNoDiv : ∀ g∈old,match g with | .div _ _ => False | _ => True)
    (hRun : gateListPolynomials P old=some values) (hLen : values.length=old.length)
    (hRel : List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) (q::outputs) (Q::polys)) :
    let B : ArithmeticCircuit n := ⟨old,q::outputs⟩
    let D := B.withDenominatorVariable
    let U : MvPolynomial (Fin (n+1)) P.Field := MvPolynomial.X 0
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ out : List (MvPolynomial (Fin (n+1)) P.Field),
        gateListPolynomials P D.gates=some out ∧
        List.Forall₂ (fun (w : ℕ) p => out[w]?=some p) D.outputs
          ((U*MvPolynomial.rename Fin.succ Q-1)::
            polys.map (fun p => U*MvPolynomial.rename Fin.succ p)) := by
  let B : ArithmeticCircuit n := ⟨old,q::outputs⟩
  obtain ⟨out,hOut,hPrefix,hOutLen,hOutRel⟩ :=
    with_denominator_variable_polynomial_run P old values q outputs Q polys hRun hLen hRel
  obtain ⟨hScalar,hDNoDiv⟩ := with_denominator_variable_gate_predicates P B hValid hNoDiv
  have hOutputs := circuit_outputs_exist_of_forall_two_values out B.withDenominatorVariable.outputs
    _ hOutRel
  have hDValid : ValidCircuit P B.withDenominatorVariable := by
    apply valid_circuit_of_polynomial_run P B.withDenominatorVariable.gates
      B.withDenominatorVariable.outputs out hOut ?_ ?_ hOutputs
    · intro g hg
      have h := hDNoDiv g hg
      cases g <;> first | trivial | exact h
    · intro g hg
      have h := hScalar g hg
      cases g <;> first | trivial | exact h
  refine ⟨hDValid,?_,out,hOut,hOutRel⟩
  intro g hg
  have h := hDNoDiv g hg
  cases g <;> first | trivial | exact h
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def circuitValueStep {n : ℕ} (P : CoefficientPresentation)
    (acc : Option (List (CircuitFunctionField P n))) (g : ArithmeticGate n) :
    Option (List (CircuitFunctionField P n)):=do
  let prior←acc
  let value←gateValue P prior g
  return prior++[value]
lemma division_free_fold_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior : List (CircuitFunctionField P n))
    (hBound : ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i])
    (hNoDiv : ∀ g∈gs,circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ out,gs.foldl (circuitValueStep P) (some prior)=some out ∧
      out.length=prior.length+gs.length ∧
      ∀ v∈out,∃ p : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  induction gs generalizing prior with
  | nil=>exact ⟨prior,rfl,by simp,hPrior⟩
  | cons g gs ih=>
    have hHead : circuitGateReferencesBelow prior.length g:=by
      have hh:=hBound ⟨0,by simp⟩
      change circuitGateReferencesBelow (prior.length+0) g at hh
      simpa only [Nat.add_zero] using hh
    obtain ⟨v,hValue,p,hPoly⟩:=division_free_gate_polynomial_value P prior g hHead
      (hNoDiv g (by simp)) hPrior
    have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by
      simp [circuitValueStep,hValue]
    have hPriorNext : ∀ w∈prior++[v],∃ q : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) q=w:=by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hPrior w hw
      · have he : w=v:=List.mem_singleton.mp hw
        subst w
        exact ⟨p,hPoly⟩
    have hTail : ∀ i : Fin gs.length,
        circuitGateReferencesBelow ((prior++[v]).length+i.val) gs[i]:=by
      intro i
      have hh:=hBound ⟨i.val+1,by simpa only [List.length_cons] using Nat.add_lt_add_right i.isLt 1⟩
      change circuitGateReferencesBelow (prior.length+(i.val+1)) gs[i] at hh
      simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
    obtain ⟨out,hOut,hLen,hOutPoly⟩:=ih (prior++[v]) hTail
      (fun g hg=>hNoDiv g (by simp [hg])) hPriorNext
    refine ⟨out,?_,?_,hOutPoly⟩
    · rw [List.foldl_cons,hStep,hOut]
    · simp only [List.length_append,List.length_singleton] at hLen
      simp only [List.length_cons]
      omega
lemma wellformed_division_free_circuit_valid {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n)
    (hScalar : ∀ g∈C.gates,match g with | .constant cs=>P.ValidScalar cs | _=>True)
    (hBound : ∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i])
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g)
    (hOutput : ∀ o∈C.outputs,o < C.gates.length) : ValidCircuit P C := by
  classical
  obtain ⟨out,hFold,hLen,hPoly⟩:=division_free_fold_polynomial_values P C.gates []
    (by simpa only [List.length_nil,Nat.zero_add] using hBound) hNoDiv (by simp)
  have hValues : circuitValues P C=some out:=hFold
  have hLength : out.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  refine ⟨hScalar,out,hValues,?_⟩
  intro o ho
  have hO : o < out.length:=by rw [hLength];exact hOutput o ho
  obtain ⟨p,hP⟩:=hPoly out[o] (List.getElem_mem hO)
  exact ⟨out[o],p,List.getElem?_eq_getElem hO,hP⟩
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma gate_value_success_references_below {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n) (v : CircuitFunctionField P n)
    (hValue : gateValue P prior g=some v) : circuitGateReferencesBelow prior.length g := by
  classical
  cases g with
  | «variable» i | constant cs => trivial
  | add a b | sub a b | mul a b | div a b =>
    constructor
    · by_contra hBound
      have hNone : prior[a]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      simp [gateValue,hNone] at hValue
    · by_contra hBound
      have hNone : prior[b]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      cases hA : prior[a]? <;> simp [gateValue,hNone,hA] at hValue
lemma circuit_value_fold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (circuitValueStep P) none=none := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    rw [List.foldl_cons,show circuitValueStep P none g=none from rfl,ih]
lemma circuit_value_fold_success_bounds {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior out : List (CircuitFunctionField P n))
    (hFold : gs.foldl (circuitValueStep P) (some prior)=some out) :
    out.length=prior.length+gs.length ∧
      ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i] := by
  classical
  induction gs generalizing prior out with
  | nil=>
    have he : prior=out:=Option.some.inj hFold
    subst out
    exact ⟨by simp,fun i=>Fin.elim0 i⟩
  | cons g gs ih=>
    cases hGate : gateValue P prior g with
    | none=>
      have hStep : circuitValueStep P (some prior) g=none:=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep,circuit_value_fold_none] at hFold
      cases hFold
    | some v=>
      have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep] at hFold
      obtain ⟨hLen,hTail⟩:=ih (prior++[v]) out hFold
      constructor
      · simp only [List.length_append,List.length_singleton] at hLen
        simp only [List.length_cons]
        omega
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · change circuitGateReferencesBelow (prior.length+0) g
          simpa only [Nat.add_zero] using gate_value_success_references_below P prior g v hGate
        · have hh:=hTail j
          change circuitGateReferencesBelow (prior.length+(j.val+1)) gs[j]
          simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
lemma valid_circuit_reference_bounds {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C) :
    (∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i]) ∧
      (∀ o∈C.outputs,o < C.gates.length) := by
  obtain ⟨values,hValues,hOutputs⟩:=hValid.2
  obtain ⟨hLen,hRefs⟩:=circuit_value_fold_success_bounds P C.gates [] values hValues
  have hLength : values.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  constructor
  · simpa only [List.length_nil,Nat.zero_add] using hRefs
  · intro o ho
    obtain ⟨v,p,hGet,hPoly⟩:=hOutputs o ho
    have hBound : o < values.length:=by
      by_contra hBad
      have hNone : values[o]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      rw [hNone] at hGet
      cases hGet
    simpa only [hLength] using hBound
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma circuit_output_polynomial_values {n m : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (F : Fin m → MvPolynomial (Fin n) P.Field) (hCount : C.outputs.length=m)
    (hFamily : ∀ j : Fin m,circuitPolynomials P C (Fin.cast hCount.symm j)=F j) :
    ∃ values : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P C.gates=some values ∧ values.length=C.gates.length ∧
      List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) C.outputs (List.ofFn F) := by
  obtain ⟨values,hRun,hPolys⟩ := polynomialCircuitValues_exists_of_valid_divisionFree P C hValid hNoDiv
  have hFraction := polynomialCircuitValues_fraction P C hNoDiv
  rw [hRun,Option.map_some] at hFraction
  have hOutputs : ∀ o∈C.outputs,∃ p,values[o]?=some p := by
    intro o ho
    obtain ⟨source,hSource,hSourceOutputs⟩ := hValid.2
    have he := Option.some.inj (hSource.symm.trans hFraction)
    subst source
    obtain ⟨v,f,hGet,hf⟩ := hSourceOutputs o ho
    simp only [List.getElem?_map] at hGet
    cases hp : values[o]? with
    | none => simp [hp] at hGet
    | some p => exact ⟨p,rfl⟩
  have hFold : C.gates.foldl (circuitValueStep P) (some [])=
      some (values.map (algebraMap _ (CircuitFunctionField P n))) := hFraction
  have hLength := (circuit_value_fold_success_bounds P C.gates [] _ hFold).1
  have hLen : values.length=C.gates.length := by
    simpa only [List.length_map,List.length_nil,Nat.zero_add] using hLength
  refine ⟨values,hRun,hLen,?_⟩
  apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_ofFn] using hCount)
  intro i hi hj
  have hiM : i < m := by simpa only [List.length_ofFn] using hj
  obtain ⟨p,hp⟩ := hOutputs C.outputs[i] (List.getElem_mem _)
  have hPoly := hPolys ⟨i,hi⟩
  have hF := hFamily ⟨i,hiM⟩
  simp only [Fin.getElem_fin,hp,Option.getD_some] at hPoly
  have he : p=F ⟨i,hiM⟩ := hPoly.symm.trans hF
  simpa only [List.get_eq_getElem,List.getElem_ofFn,he] using hp
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma polynomial_aps_image_closure_model (P : CoefficientPresentation) {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) P.Field) :
    PolynomialAPS P F ↔
      (0 : Affine (AlgebraicClosure P.Field) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap P.Field (AlgebraicClosure P.Field)) (F i)) := by
  have he : evaluate (fun i => MvPolynomial.map
      (algebraMap P.Field (AlgebraicClosure P.Field)) (F i))=
      (fun x i => MvPolynomial.eval₂ (algebraMap P.Field (AlgebraicClosure P.Field)) x (F i)) := by
    funext x i
    exact MvPolynomial.eval_map _ _ _
  unfold PolynomialAPS imageClosure
  rw [he]
lemma polynomial_aps_base_relations (P : CoefficientPresentation) {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) P.Field) :
    PolynomialAPS P F ↔
      ∀ p : MvPolynomial (Fin m) P.Field, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Fin m → P.Field) p=0 :=
  (polynomial_aps_image_closure_model P F).trans
    (origin_relations_descent (E := AlgebraicClosure P.Field) F)
lemma polynomial_aps_common_denominator (P : CoefficientPresentation) {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) P.Field) (Q : MvPolynomial (Fin n) P.Field)
    (hQ : Q≠0) :
    PolynomialAPS P
      (Fin.cases (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ Q - 1)
        (fun i => MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (Q*F i))) ↔
      PolynomialAPS P F := by
  let f := algebraMap P.Field (AlgebraicClosure P.Field)
  let FE : Fin m → MvPolynomial (Fin n) (AlgebraicClosure P.Field) :=
    fun i => MvPolynomial.map f (F i)
  let QE := MvPolynomial.map f Q
  have hQE : QE≠0 := by
    simpa only [QE,map_zero] using (MvPolynomial.map_injective f f.injective).ne hQ
  rw [polynomial_aps_image_closure_model,polynomial_aps_image_closure_model]
  have hMap : (fun j : Fin (m+1) => MvPolynomial.map f
      (Fin.cases (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ Q - 1)
        (fun i => MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (Q*F i)) j)) =
      Fin.cases (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ QE - 1)
        (fun i => MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (QE*FE i)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;>
      simp [FE,QE,MvPolynomial.map_rename]
  rw [show algebraMap P.Field (AlgebraicClosure P.Field)=f from rfl,hMap]
  exact common_denominator_aps FE QE hQE
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_aps_fin_output_cast (P : CoefficientPresentation) {n m k : ℕ}
    (F : Fin m → MvPolynomial (Fin n) P.Field) (h : m=k) :
    PolynomialAPS P (fun j : Fin k => F (Fin.cast h.symm j)) ↔ PolynomialAPS P F := by
  subst k
  rfl
lemma division_removed_circuit_correctness_proof {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let D := divisionRemovedCircuit C
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS P (circuitPolynomials P D) ↔ PolynomialAPS P (circuitPolynomials P C)) ∧
      ∃ hCount : D.outputs.length=C.outputs.length+1,
        ∃ Q : MvPolynomial (Fin n) P.Field, Q≠0 ∧
          ∀ j : Fin (C.outputs.length+1),
            circuitPolynomials P D (Fin.cast hCount.symm j)=
              Fin.cases
                (MvPolynomial.X 0*MvPolynomial.rename Fin.succ Q-1)
                (fun i => MvPolynomial.X 0*MvPolynomial.rename Fin.succ
                  (Q*circuitPolynomials P C i)) j := by
  classical
  let B := commonDenominatorCircuit C
  let D := divisionRemovedCircuit C
  obtain ⟨hBValid,hBNoDiv,hBCount,Q,hQ,hBFamily⟩ :=
    common_denominator_circuit_correctness P C hValid
  change ValidCircuit P B at hBValid
  change B.outputs.length=C.outputs.length+1 at hBCount
  let F : Fin (C.outputs.length+1) → MvPolynomial (Fin n) P.Field :=
    Fin.cases Q (fun i => Q*circuitPolynomials P C i)
  obtain ⟨values,hRun,hLen,hRelation⟩ := circuit_output_polynomial_values P B hBValid
    (by intro g hg;have h:=hBNoDiv g hg;cases g <;> first | trivial | exact h)
    F hBCount hBFamily
  simp only [F,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ] at hRelation
  cases hOutputs : B.outputs with
  | nil =>
    rw [hOutputs] at hRelation
    cases hRelation
  | cons q outputs =>
    have hStruct : (⟨B.gates,q::outputs⟩ : ArithmeticCircuit n)=B := by
      calc
        (⟨B.gates,q::outputs⟩ : ArithmeticCircuit n)=⟨B.gates,B.outputs⟩ :=
          congrArg (fun os => (⟨B.gates,os⟩ : ArithmeticCircuit n)) hOutputs.symm
        _ = B := by cases B;rfl
    have hRel : List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) (q::outputs)
        (Q::List.ofFn (fun i : Fin C.outputs.length => Q*circuitPolynomials P C i)) := by
      simpa only [hOutputs] using hRelation
    obtain ⟨hDValid,hDNoDiv,out,hDRun,hDRel⟩ :=
      with_denominator_variable_realization P B.gates q outputs Q
        (List.ofFn (fun i : Fin C.outputs.length => Q*circuitPolynomials P C i)) values
        (by rw [hStruct];exact hBValid)
        (by intro g hg;have h:=hBNoDiv g hg;cases g <;> first | trivial | exact h)
        hRun hLen hRel
    rw [hStruct] at hDValid hDNoDiv hDRun hDRel
    change ValidCircuit P D at hDValid
    change gateListPolynomials P D.gates=some out at hDRun
    let G : Fin (C.outputs.length+1) → MvPolynomial (Fin (n+1)) P.Field :=
      Fin.cases (MvPolynomial.X 0*MvPolynomial.rename Fin.succ Q-1)
        (fun i => MvPolynomial.X 0*MvPolynomial.rename Fin.succ (Q*circuitPolynomials P C i))
    have hGRel : List.Forall₂
        (fun (w : ℕ) (p : MvPolynomial (Fin (n+1)) P.Field) => out[w]?=some p)
        D.outputs (List.ofFn G) := by
      simpa only [D,divisionRemovedCircuit,B,G,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.map_ofFn,
        Function.comp_def] using hDRel
    obtain ⟨hCountRaw,hDFamily⟩ := circuit_polynomial_family_from_run P D out (List.ofFn G)
      hDRun (by intro g hg;have h:=hDNoDiv g hg;cases g <;> first | trivial | exact h) hGRel
    have hCount : D.outputs.length=C.outputs.length+1 := division_removed_circuit_output_count C
    have hFamily : ∀ j : Fin (C.outputs.length+1),
        circuitPolynomials P D (Fin.cast hCount.symm j)=G j := by
      intro j
      have hj : j.val<(List.ofFn G).length := by simpa only [List.length_ofFn] using j.isLt
      have he := hDFamily ⟨j.val,hj⟩
      simp only [Fin.getElem_fin,List.getElem_ofFn] at he
      convert he using 1 <;> congr 1 <;> apply Fin.ext <;> rfl
    have hCast := polynomial_aps_fin_output_cast P (circuitPolynomials P D) hCount
    rw [funext hFamily] at hCast
    have hAPSG : PolynomialAPS P G ↔ PolynomialAPS P (circuitPolynomials P C) :=
      polynomial_aps_common_denominator P (circuitPolynomials P C) Q hQ
    refine ⟨hDValid,?_,hCast.symm.trans hAPSG,hCount,Q,hQ,hFamily⟩
    intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
end APSCounting893.Main
end Component_17

open APSCounting893.Main
theorem solution {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let D := divisionRemovedCircuit C
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS P (circuitPolynomials P D) ↔ PolynomialAPS P (circuitPolynomials P C)) ∧
      ∃ hCount : D.outputs.length=C.outputs.length+1,
        ∃ Q : MvPolynomial (Fin n) P.Field, Q≠0 ∧
          ∀ j : Fin (C.outputs.length+1),
            circuitPolynomials P D (Fin.cast hCount.symm j)=
              Fin.cases
                (MvPolynomial.X 0*MvPolynomial.rename Fin.succ Q-1)
                (fun i => MvPolynomial.X 0*MvPolynomial.rename Fin.succ
                  (Q*circuitPolynomials P C i)) j := by
  exact division_removed_circuit_correctness_proof P C hValid
