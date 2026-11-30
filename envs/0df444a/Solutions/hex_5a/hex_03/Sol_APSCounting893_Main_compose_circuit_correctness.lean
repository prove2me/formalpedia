-- Prove2me | solution 1 for APSCounting893.Main.compose_circuit_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T13:24:31.15622+00:00
-- url     : https://prove2.me/submissions/5ed5e034-d047-4a34-b2fe-0e7f85de6357

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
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
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma appended_shift_lookup {α : Type} (xs ys : List α) (a : ℕ) :
    (xs++ys)[xs.length+a]?=ys[a]? := by
  rw [List.getElem?_append_right (by omega)]
  simp
lemma polynomial_gate_value_substitute_inputs {n r : ℕ} (P : CoefficientPresentation)
    (U : Fin n → MvPolynomial (Fin r) P.Field)
    (base : List (MvPolynomial (Fin r) P.Field))
    (prior : List (MvPolynomial (Fin n) P.Field)) (inputs : List ℕ) (zeroWire : ℕ)
    (hZero : base[zeroWire]?=some 0)
    (hInputs : ∀ i : Fin n,base[inputs[i.val]?.getD 0]?=some (U i))
    (g : ArithmeticGate n) :
    polynomialGateValue P (base++prior.map (MvPolynomial.eval₂Hom MvPolynomial.C U))
      (g.substituteInputWires base.length zeroWire inputs)=
      (polynomialGateValue P prior g).map (MvPolynomial.eval₂Hom MvPolynomial.C U) := by
  have hZ : (base++prior.map (MvPolynomial.eval₂Hom MvPolynomial.C U))[zeroWire]?=some 0 :=
    prefix_get_some ⟨_,rfl⟩ hZero
  cases g with
  | «variable» i =>
    have hI : (base++prior.map (MvPolynomial.eval₂Hom MvPolynomial.C U))[inputs[i.val]?.getD 0]?=some (U i) := prefix_get_some ⟨_,rfl⟩ (hInputs i)
    simp only [ArithmeticGate.substituteInputWires,polynomialGateValue,hI,hZ,Option.map_some]
    simp
  | constant cs => simp [ArithmeticGate.substituteInputWires,polynomialGateValue]
  | div a b => rfl
  | add a b | sub a b | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [ArithmeticGate.substituteInputWires,polynomialGateValue,appended_shift_lookup,
        List.getElem?_map,ha,hb,map_add,map_sub,map_mul]
lemma polynomial_step_substitute_inputs {n r : ℕ} (P : CoefficientPresentation)
    (U : Fin n → MvPolynomial (Fin r) P.Field)
    (base : List (MvPolynomial (Fin r) P.Field))
    (prior : Option (List (MvPolynomial (Fin n) P.Field))) (inputs : List ℕ) (zeroWire : ℕ)
    (hZero : base[zeroWire]?=some 0)
    (hInputs : ∀ i : Fin n,base[inputs[i.val]?.getD 0]?=some (U i))
    (g : ArithmeticGate n) :
    polynomialCircuitStep P
      (prior.map (fun ps => base++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)))
      (g.substituteInputWires base.length zeroWire inputs)=
      (polynomialCircuitStep P prior g).map
        (fun ps => base++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)) := by
  cases prior with
  | none => rfl
  | some values =>
    change (polynomialGateValue P (base++values.map (MvPolynomial.eval₂Hom MvPolynomial.C U))
      (g.substituteInputWires base.length zeroWire inputs)).bind
        (fun value => some ((base++values.map (MvPolynomial.eval₂Hom MvPolynomial.C U))++[value]))=_
    rw [polynomial_gate_value_substitute_inputs P U base values inputs zeroWire hZero hInputs]
    cases hValue : polynomialGateValue P values g <;>
      simp [polynomialCircuitStep,hValue,List.map_append,List.append_assoc]
lemma gate_list_substitute_inputs {n r : ℕ} (P : CoefficientPresentation)
    (U : Fin n → MvPolynomial (Fin r) P.Field)
    (base : List (ArithmeticGate r)) (values : List (MvPolynomial (Fin r) P.Field))
    (hBase : gateListPolynomials P base=some values) (hLen : values.length=base.length)
    (inputs : List ℕ) (zeroWire : ℕ)
    (hZero : values[zeroWire]?=some 0)
    (hInputs : ∀ i : Fin n,values[inputs[i.val]?.getD 0]?=some (U i))
    (gs : List (ArithmeticGate n)) :
    gateListPolynomials P (base++gs.map (ArithmeticGate.substituteInputWires base.length zeroWire inputs))=
      (gateListPolynomials P gs).map
        (fun ps => values++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)) := by
  have hFold (xs : List (ArithmeticGate n)) (prior : Option (List (MvPolynomial (Fin n) P.Field))) :
      (xs.map (ArithmeticGate.substituteInputWires values.length zeroWire inputs)).foldl
        (polynomialCircuitStep P)
        (prior.map (fun ps => values++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)))=
      (xs.foldl (polynomialCircuitStep P) prior).map
        (fun ps => values++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)) := by
    induction xs generalizing prior with
    | nil => rfl
    | cons g xs ih =>
      simp only [List.map_cons,List.foldl_cons,
        polynomial_step_substitute_inputs P U values prior inputs zeroWire hZero hInputs g]
      exact ih _
  change (base++gs.map _).foldl (polynomialCircuitStep P) (some [])=_
  rw [List.foldl_append]
  change (gs.map _).foldl (polynomialCircuitStep P) (gateListPolynomials P base)=_
  rw [hBase,←hLen]
  simpa only [Option.map_some,List.map_nil,List.append_nil,gateListPolynomials] using hFold gs (some [])
end APSCounting893.Main
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma valid_circuit_output_lookup {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ∃ values : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P C.gates=some values ∧ values.length=C.gates.length ∧
      ∀ j : Fin C.outputs.length,values[C.outputs[j]]?=some (circuitPolynomials P C j) := by
  obtain ⟨values,hRun,hLen,hOut⟩ := circuit_output_polynomial_values P C hValid hNoDiv
    (circuitPolynomials P C) rfl (fun _ => rfl)
  refine ⟨values,hRun,hLen,?_⟩
  intro j
  have h := hOut.get j.isLt (by simpa using j.isLt)
  simpa only [List.get_eq_getElem,List.getElem_ofFn,Fin.getElem_fin] using h
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma compose_circuit_correctness_proof {n r : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (B : ArithmeticCircuit r)
    (hC : ValidCircuit P C) (hB : ValidCircuit P B)
    (hCNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hBNoDiv : ∀ g∈B.gates,match g with | .div _ _ => False | _ => True)
    (hCount : B.outputs.length=n) :
    ValidCircuit P (composeCircuit C B) ∧
      (∀ g∈(composeCircuit C B).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (composeCircuit C B).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials P (composeCircuit C B) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i : Fin n => circuitPolynomials P B (Fin.cast hCount.symm i))
              (circuitPolynomials P C j) := by
  classical
  obtain ⟨bs,hBRun,hBLen,hBLookup⟩ := valid_circuit_output_lookup P B hB hBNoDiv
  obtain ⟨cs,hCRun,hCLen,hCLookup⟩ := valid_circuit_output_lookup P C hC hCNoDiv
  let U : Fin n → MvPolynomial (Fin r) P.Field :=
    fun i => circuitPolynomials P B (Fin.cast hCount.symm i)
  let phi := MvPolynomial.eval₂Hom MvPolynomial.C U
  let base := B.gates++[.constant []]
  let values := bs++[0]
  let out := values++cs.map phi
  let D := composeCircuit C B
  have hBase : gateListPolynomials P base=some values := by
    apply gate_list_append_value P B.gates (.constant []) bs 0 hBRun
    simp [polynomialGateValue,CoefficientPresentation.scalar]
  have hLen : values.length=base.length := by
    simp only [values,base,List.length_append,List.length_cons,List.length_nil,hBLen]
  have hZero : values[B.gates.length]?=some 0 := by
    dsimp only [values]
    rw [←hBLen]
    simp
  have hInputs (i : Fin n) : values[B.outputs[i.val]?.getD 0]?=some (U i) := by
    have hi : i.val < B.outputs.length := by rw [hCount];exact i.isLt
    have h := prefix_get_some (ys := values) ⟨[0],rfl⟩ (hBLookup ⟨i.val,hi⟩)
    have he : (⟨i.val,hi⟩ : Fin B.outputs.length)=Fin.cast hCount.symm i := Fin.ext rfl
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some,Fin.getElem_fin,Fin.val_cast,he,U] using h
  have hRun : gateListPolynomials P D.gates=some out := by
    have h := gate_list_substitute_inputs P U base values hBase hLen
      B.outputs B.gates.length hZero hInputs C.gates
    rw [hCRun,Option.map_some] at h
    exact h
  have hOutCount : D.outputs.length=C.outputs.length := compose_circuit_output_count C B
  have hLookup (j : Fin C.outputs.length) :
      out[D.outputs[Fin.cast hOutCount.symm j]]?=some (phi (circuitPolynomials P C j)) := by
    change out[(C.outputs.map (fun o => base.length+o))[Fin.cast hOutCount.symm j]]?=_
    simp only [Fin.getElem_fin,Fin.val_cast,List.getElem_map]
    change out[base.length+C.outputs[j.val]]?=_
    rw [←hLen]
    exact (appended_shift_lookup values (cs.map phi) C.outputs[j.val]).trans
      (by
        have h := hCLookup j
        simp only [Fin.getElem_fin] at h
        rw [List.getElem?_map,h]
        rfl)
  have hNoDiv : ∀ g∈D.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · rcases List.mem_append.mp hg with hg|hg
      · exact hBNoDiv g hg
      · simp only [List.mem_singleton] at hg
        subst g
        trivial
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      have h := hCNoDiv a ha
      cases a <;> first | trivial | exact h
  have hScalar : ∀ g∈D.gates,match g with | .constant v => P.ValidScalar v | _ => True := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · rcases List.mem_append.mp hg with hg|hg
      · exact hB.1 g hg
      · simp only [List.mem_singleton] at hg
        subst g
        change P.ValidScalar []
        cases P <;> simp [CoefficientPresentation.ValidScalar]
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      have h := hC.1 a ha
      cases a <;> first | trivial | exact h
  have hOutputs : ∀ o∈D.outputs,∃ p,out[o]?=some p := by
    intro o ho
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ho
    have h := hLookup (Fin.cast hOutCount ⟨i,hi⟩)
    have hh : out[D.outputs[i]]?=some (phi (circuitPolynomials P C (Fin.cast hOutCount ⟨i,hi⟩))) := by
      simpa only [Fin.getElem_fin,Fin.val_cast] using h
    exact ⟨_,by simpa only [he] using hh⟩
  have hValid : ValidCircuit P D :=
    valid_circuit_of_polynomial_run P D.gates D.outputs out hRun hNoDiv hScalar hOutputs
  have hFraction := polynomialCircuitValues_fraction P D hNoDiv
  change circuitValues P D=(gateListPolynomials P D.gates).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  refine ⟨hValid,hNoDiv,hOutCount,?_⟩
  intro j
  rw [circuitPolynomials_eq_of_polynomial_values P D out hFraction,hLookup j]
  rfl
end APSCounting893.Main
end Component_9

open APSCounting893.Main
theorem solution {n r : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (B : ArithmeticCircuit r)
    (hC : ValidCircuit P C) (hB : ValidCircuit P B)
    (hCNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hBNoDiv : ∀ g∈B.gates,match g with | .div _ _ => False | _ => True)
    (hCount : B.outputs.length=n) :
    ValidCircuit P (composeCircuit C B) ∧
      (∀ g∈(composeCircuit C B).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (composeCircuit C B).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials P (composeCircuit C B) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i : Fin n => circuitPolynomials P B (Fin.cast hCount.symm i))
              (circuitPolynomials P C j) := by
  obtain ⟨hv,hn,hc,he⟩ := APSCounting893.Main.compose_circuit_correctness_proof P C B hC hB hCNoDiv hBNoDiv hCount
  refine ⟨hv,?_,hc,he⟩
  intro g hg
  have h := hn g hg
  cases g <;> first | trivial | exact h
