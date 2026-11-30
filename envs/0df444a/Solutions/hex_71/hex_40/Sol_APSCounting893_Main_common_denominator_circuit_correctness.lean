-- Prove2me | solution 1 for APSCounting893.Main.common_denominator_circuit_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:48:00.53506+00:00
-- url     : https://prove2.me/submissions/5968d498-5519-46d9-a5fb-150ea0c4a244

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_de.hex_d1.Def_APSCounting893_Main_CommonDenominatorCircuitBuilder
import Definitions.hex_f7.hex_6a.Def_APSCounting893_Main_FractionCircuitBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main

lemma compile_fraction_gate_prefix {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n) :
    gs <+: (compileFractionGate gs pairs g).1 := by
  cases g <;> exact List.prefix_append _ _
lemma compile_fraction_gate_length {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n) :
    (compileFractionGate gs pairs g).1.length ≤ gs.length+4 := by
  cases g <;> simp [compileFractionGate] <;> omega
lemma compile_fraction_gate_division_free {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n)
    (hgs : ∀ h∈gs, match h with | .div _ _ => False | _ => True) :
    ∀ h∈(compileFractionGate gs pairs g).1,
      match h with | .div _ _ => False | _ => True := by
  cases g <;> intro h hh
  all_goals simp only [compileFractionGate,List.mem_append,List.mem_cons,List.mem_singleton] at hh
  all_goals aesop
lemma compile_fraction_gates_length {n : ℕ} (input gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) :
    (compileFractionGates input gs pairs).1.length ≤ gs.length+4*input.length := by
  induction input generalizing gs pairs with
  | nil => simp [compileFractionGates]
  | cons g input ih =>
    change (compileFractionGates input (compileFractionGate gs pairs g).1
      (pairs++[(compileFractionGate gs pairs g).2])).1.length ≤ _
    have h1 := ih (compileFractionGate gs pairs g).1 (pairs++[(compileFractionGate gs pairs g).2])
    have h2 := compile_fraction_gate_length gs pairs g
    simp only [List.length_cons]
    omega
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma compile_wire_product_prefix {n : ℕ} (factors : List ℕ) (gs : List (ArithmeticGate n))
    (a : ℕ) : gs <+: (compileWireProduct factors gs a).1 := by
  induction factors generalizing gs a with
  | nil => exact List.prefix_refl _
  | cons b factors ih =>
    exact (List.prefix_append _ _).trans (ih (gs++[.mul a b]) gs.length)
lemma compile_wire_product_count {n : ℕ} (factors : List ℕ) (gs : List (ArithmeticGate n))
    (a : ℕ) : (compileWireProduct factors gs a).1.length=gs.length+factors.length := by
  induction factors generalizing gs a with
  | nil => simp [compileWireProduct]
  | cons b factors ih =>
    have hh := ih (gs++[.mul a b]) gs.length
    simp only [List.length_append,List.length_singleton] at hh
    change (compileWireProduct factors (gs++[.mul a b]) gs.length).1.length=_
    simp only [List.length_cons]
    omega
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma compile_common_numerators_prefix {n : ℕ} (all : List (ℕ × ℕ))
    (inputs : List (ℕ × (ℕ × ℕ))) (gs : List (ArithmeticGate n)) :
    gs <+: (compileCommonNumerators all inputs gs).1 := by
  induction inputs generalizing gs with
  | nil => exact List.prefix_refl _
  | cons p rest ih =>
    exact (compile_wire_product_prefix _ gs p.2.1).trans (ih _)
lemma compile_common_numerators_gate_count {n : ℕ} (all : List (ℕ × ℕ))
    (inputs : List (ℕ × (ℕ × ℕ))) (gs : List (ArithmeticGate n)) :
    (compileCommonNumerators all inputs gs).1.length ≤ gs.length+inputs.length*all.length := by
  induction inputs generalizing gs with
  | nil => simp [compileCommonNumerators]
  | cons p rest ih =>
    let factors := (all.eraseIdx p.1).map Prod.snd
    have hFactors : factors.length≤all.length := by
      simpa only [factors,List.length_map] using List.length_eraseIdx_le all p.1
    have hCount := compile_wire_product_count factors gs p.2.1
    have hTail := ih (compileWireProduct factors gs p.2.1).1
    change (compileCommonNumerators all rest (compileWireProduct factors gs p.2.1).1).1.length≤_
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
lemma common_denominator_circuit_gate_bound {n : ℕ} (C : ArithmeticCircuit n) :
    (commonDenominatorCircuit C).gates.length≤
      1+4*C.gates.length+C.outputs.length+C.outputs.length*C.outputs.length := by
  let data := compileFractionGates C.gates [.constant [1]] []
  let selected := C.outputs.map (fun o => data.2[o]?.getD (0,0))
  let common := compileWireProduct (selected.map Prod.snd) data.1 0
  have hData := compile_fraction_gates_length C.gates [.constant [1]] []
  have hCommon := compile_wire_product_count (selected.map Prod.snd) data.1 0
  have hNum := compile_common_numerators_gate_count selected
    (selected.zipIdx.map (fun q => (q.2,q.1))) common.1
  have hSelected : selected.length=C.outputs.length := by simp [selected]
  simp only [List.length_singleton] at hData
  change data.1.length≤_ at hData
  change common.1.length=_ at hCommon
  simp only [List.length_map,hSelected] at hCommon
  simp only [List.length_map,List.length_zipIdx,hSelected] at hNum
  change (compileCommonNumerators selected
    (selected.zipIdx.map (fun q => (q.2,q.1))) common.1).1.length≤_
  omega
end APSCounting893.Main
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_wire_product_correct {n : ℕ} (P : CoefficientPresentation)
    (factors : List ℕ) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field)) (a : ℕ)
    (x : MvPolynomial (Fin n) P.Field) (f : ℕ → MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some x)
    (hFactors : ∀ b∈factors,values[b]?=some (f b)) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileWireProduct factors gs a).1=some out ∧
      values <+: out ∧ out.length=(compileWireProduct factors gs a).1.length ∧
      out[(compileWireProduct factors gs a).2]?=some (x*(factors.map f).prod) := by
  induction factors generalizing gs values a x with
  | nil =>
    refine ⟨values,hRun,List.prefix_refl _,hLen,?_⟩
    simpa only [compileWireProduct,List.map_nil,List.prod_nil,mul_one] using ha
  | cons b factors ih =>
    have hRun' : gateListPolynomials P (gs++[.mul a b])=
        some (values++[x*f b]) :=
      gate_list_append_mul P gs values a b x (f b) hRun ha (hFactors b (by simp))
    have hPrefix : values <+: values++[x*f b] := List.prefix_append _ _
    have hLen' : (values++[x*f b]).length=(gs++[ArithmeticGate.mul a b]).length := by
      simp only [List.length_append,List.length_singleton,hLen]
    have ha' : (values++[x*f b])[gs.length]?=some (x*f b) := by
      rw [←hLen]
      exact append_lookup_last values _
    have hTail : ∀ c∈factors,(values++[x*f b])[c]?=some (f c) := by
      intro c hc
      exact prefix_get_some hPrefix (hFactors c (by simp [hc]))
    obtain ⟨out,hOut,hOutPrefix,hOutLen,hValue⟩ :=
      ih (gs++[.mul a b]) (values++[x*f b]) gs.length (x*f b) hRun' hLen' ha' hTail
    refine ⟨out,hOut,hPrefix.trans hOutPrefix,hOutLen,?_⟩
    simpa only [compileWireProduct,List.map_cons,List.prod_cons,mul_assoc] using hValue
lemma compile_wire_product_gate_predicate {n : ℕ}
    (Good : ArithmeticGate n → Prop) (hMul : ∀ a b,Good (.mul a b))
    (factors : List ℕ) (gs : List (ArithmeticGate n)) (a : ℕ)
    (hGs : ∀ g∈gs,Good g) :
    ∀ g∈(compileWireProduct factors gs a).1,Good g := by
  induction factors generalizing gs a with
  | nil => exact hGs
  | cons b factors ih =>
    apply ih
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact hGs g hg
    · have he : g=ArithmeticGate.mul a b := List.mem_singleton.mp hg
      exact he ▸ hMul a b
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_common_numerators_correct {n : ℕ} (P : CoefficientPresentation)
    (all : List (ℕ × ℕ)) (inputs : List (ℕ × (ℕ × ℕ)))
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (N D : ℕ → MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hNums : ∀ p∈inputs,values[p.2.1]?=some (N p.2.1))
    (hDens : ∀ p∈all,values[p.2]?=some (D p.2)) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileCommonNumerators all inputs gs).1=some out ∧
      values <+: out ∧ out.length=(compileCommonNumerators all inputs gs).1.length ∧
      List.Forall₂ (fun w p => out[w]?=some (N p.2.1 *
        ((all.eraseIdx p.1).map (fun q => D q.2)).prod))
        (compileCommonNumerators all inputs gs).2 inputs := by
  induction inputs generalizing gs values with
  | nil => exact ⟨values,hRun,List.prefix_refl _,hLen,List.Forall₂.nil⟩
  | cons p rest ih =>
    let factors := (all.eraseIdx p.1).map Prod.snd
    have hFactors : ∀ b∈factors,values[b]?=some (D b) := by
      intro b hb
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      exact hDens q (List.mem_of_mem_eraseIdx hq)
    obtain ⟨next,hNext,hPrefix,hNextLen,hProduct⟩ :=
      compile_wire_product_correct P factors gs values p.2.1 (N p.2.1) D
        hRun hLen (hNums p (by simp)) hFactors
    have hTailNums : ∀ q∈rest,next[q.2.1]?=some (N q.2.1) := by
      intro q hq
      exact prefix_get_some hPrefix (hNums q (by simp [hq]))
    have hTailDens : ∀ q∈all,next[q.2]?=some (D q.2) := by
      intro q hq
      exact prefix_get_some hPrefix (hDens q hq)
    obtain ⟨out,hOut,hOutPrefix,hOutLen,hOutRelation⟩ :=
      ih (compileWireProduct factors gs p.2.1).1 next hNext hNextLen hTailNums hTailDens
    refine ⟨out,hOut,hPrefix.trans hOutPrefix,hOutLen,?_⟩
    apply List.Forall₂.cons ?_ hOutRelation
    have hVal := prefix_get_some hOutPrefix hProduct
    simpa only [factors,List.map_map,Function.comp_def] using hVal
lemma compile_common_numerators_gate_predicate {n : ℕ}
    (Good : ArithmeticGate n → Prop) (hMul : ∀ a b,Good (.mul a b))
    (all : List (ℕ × ℕ)) (inputs : List (ℕ × (ℕ × ℕ)))
    (gs : List (ArithmeticGate n)) (hGs : ∀ g∈gs,Good g) :
    ∀ g∈(compileCommonNumerators all inputs gs).1,Good g := by
  induction inputs generalizing gs with
  | nil => exact hGs
  | cons p rest ih =>
    exact ih _ (compile_wire_product_gate_predicate Good hMul _ gs p.2.1 hGs)
end APSCounting893.Main
end Component_8

section Component_9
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
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma fraction_add_block_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b c d : ℕ) (A B C D : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some A) (hb : values[b]?=some B)
    (hc : values[c]?=some C) (hd : values[d]?=some D) :
    gateListPolynomials P (gs++[.mul a d,.mul c b,
      .add gs.length (gs.length+1),.mul b d])=
      some (values++[A*D,C*B,A*D+C*B,B*D]) := by
  have haB := (List.getElem?_eq_some_iff.mp ha).1
  have hbB := (List.getElem?_eq_some_iff.mp hb).1
  have hcB := (List.getElem?_eq_some_iff.mp hc).1
  have hdB := (List.getElem?_eq_some_iff.mp hd).1
  have haV := (List.getElem?_eq_some_iff.mp ha).2
  have hbV := (List.getElem?_eq_some_iff.mp hb).2
  have hcV := (List.getElem?_eq_some_iff.mp hc).2
  have hdV := (List.getElem?_eq_some_iff.mp hd).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun,←hLen]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    ha,hb,hc,hd,haB,hbB,hcB,hdB,haV,hbV,hcV,hdV,List.append_assoc]
lemma fraction_sub_block_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b c d : ℕ) (A B C D : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some A) (hb : values[b]?=some B)
    (hc : values[c]?=some C) (hd : values[d]?=some D) :
    gateListPolynomials P (gs++[.mul a d,.mul c b,
      .sub gs.length (gs.length+1),.mul b d])=
      some (values++[A*D,C*B,A*D-C*B,B*D]) := by
  have haB := (List.getElem?_eq_some_iff.mp ha).1
  have hbB := (List.getElem?_eq_some_iff.mp hb).1
  have hcB := (List.getElem?_eq_some_iff.mp hc).1
  have hdB := (List.getElem?_eq_some_iff.mp hd).1
  have haV := (List.getElem?_eq_some_iff.mp ha).2
  have hbV := (List.getElem?_eq_some_iff.mp hb).2
  have hcV := (List.getElem?_eq_some_iff.mp hc).2
  have hdV := (List.getElem?_eq_some_iff.mp hd).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun,←hLen]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    ha,hb,hc,hd,haB,hbB,hcB,hdB,haV,hbV,hcV,hdV,List.append_assoc]
lemma fraction_mul_pair_block_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b c d : ℕ) (A B C D : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some A) (hb : values[b]?=some B)
    (hc : values[c]?=some C) (hd : values[d]?=some D) :
    gateListPolynomials P (gs++[.mul a b,.mul c d])=
      some (values++[A*B,C*D]) := by
  have haB := (List.getElem?_eq_some_iff.mp ha).1
  have hbB := (List.getElem?_eq_some_iff.mp hb).1
  have hcB := (List.getElem?_eq_some_iff.mp hc).1
  have hdB := (List.getElem?_eq_some_iff.mp hd).1
  have haV := (List.getElem?_eq_some_iff.mp ha).2
  have hbV := (List.getElem?_eq_some_iff.mp hb).2
  have hcV := (List.getElem?_eq_some_iff.mp hc).2
  have hdV := (List.getElem?_eq_some_iff.mp hd).2
  change gs.foldl (polynomialCircuitStep P) (some [])=some values at hRun
  simp only [gateListPolynomials,List.foldl_append]
  rw [hRun]
  simp [List.foldl_cons,polynomialCircuitStep,polynomialGateValue,List.getElem?_append,
    ha,hb,hc,hd,haB,hbB,hcB,hdB,haV,hbV,hcV,hdV,List.append_assoc]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
abbrev PolynomialFractionPair (K : Type) [Field K] (n : ℕ) :=
  MvPolynomial (Fin n) K × MvPolynomial (Fin n) K
noncomputable def PolynomialFractionPair.value {K : Type} [Field K] {n : ℕ}
    (p : PolynomialFractionPair K n) : FractionRing (MvPolynomial (Fin n) K) :=
  algebraMap (MvPolynomial (Fin n) K) _ p.1 / algebraMap (MvPolynomial (Fin n) K) _ p.2
noncomputable def PolynomialFractionPair.add {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.2+q.1*p.2,p.2*q.2)
noncomputable def PolynomialFractionPair.sub {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.2-q.1*p.2,p.2*q.2)
noncomputable def PolynomialFractionPair.mul {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.1,p.2*q.2)
noncomputable def PolynomialFractionPair.div {K : Type} [Field K] {n : ℕ}
    (p q : PolynomialFractionPair K n) : PolynomialFractionPair K n :=
  (p.1*q.2,p.2*q.1)
noncomputable def polynomialFractionGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (PolynomialFractionPair P.Field n)) :
    ArithmeticGate n → Option (PolynomialFractionPair P.Field n)
  | .variable i => some (MvPolynomial.X i,1)
  | .constant cs => some (MvPolynomial.C (P.scalar cs),1)
  | .add a b => do return (←prior[a]?).add (←prior[b]?)
  | .sub a b => do return (←prior[a]?).sub (←prior[b]?)
  | .mul a b => do return (←prior[a]?).mul (←prior[b]?)
  | .div a b => do return (←prior[a]?).div (←prior[b]?)
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma list_forall_two_lookup_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {i : ℕ} {y : β} (hy : ys[i]?=some y) :
    ∃ x, xs[i]?=some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | @cons x z xs ys hx ht ih =>
    cases i with
    | zero =>
      have he : z=y := Option.some.inj hy
      subst y
      exact ⟨x,rfl,hx⟩
    | succ i =>
      exact ih hy
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma compile_fraction_gate_polynomial_correct {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (values : List (MvPolynomial (Fin n) P.Field))
    (prior : List (PolynomialFractionPair P.Field n)) (g : ArithmeticGate n)
    (p : PolynomialFractionPair P.Field n)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hOne : values[0]?=some 1)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧
      values[w.2]?=some q.2) wires prior)
    (hGate : polynomialFractionGateValue P prior g=some p) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileFractionGate gs wires g).1=some out ∧
      values <+: out ∧ out.length=(compileFractionGate gs wires g).1.length ∧
      out[(compileFractionGate gs wires g).2.1]?=some p.1 ∧
      out[(compileFractionGate gs wires g).2.2]?=some p.2 := by
  cases g with
  | «variable» i =>
    have he : (MvPolynomial.X i,1)=p := Option.some.inj hGate
    subst p
    refine ⟨values++[MvPolynomial.X i],gate_list_append_variable P gs values i hRun,
      ⟨_,rfl⟩,?_,?_,?_⟩
    · simp [compileFractionGate,hLen]
    · simpa only [compileFractionGate,←hLen] using append_lookup_last values (MvPolynomial.X i)
    · exact prefix_get_some (List.prefix_append _ _) hOne
  | «constant» cs =>
    have he : (MvPolynomial.C (P.scalar cs),1)=p := Option.some.inj hGate
    subst p
    refine ⟨values++[MvPolynomial.C (P.scalar cs)],gate_list_append_constant P gs values cs hRun,
      ⟨_,rfl⟩,?_,?_,?_⟩
    · simp [compileFractionGate,hLen]
    · simpa only [compileFractionGate,←hLen] using append_lookup_last values (MvPolynomial.C (P.scalar cs))
    · exact prefix_get_some (List.prefix_append _ _) hOne
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.2,B.1*A.2,A.1*B.2+B.1*A.2,A.2*B.2],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_add_block_polynomial_run P gs values wa.1 wa.2 wb.1 wb.2
          A.1 A.2 B.1 B.2 hRun hLen hA.1 hA.2 hB.1 hB.2
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.add,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.add,←hLen,List.getElem?_append]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.2,B.1*A.2,A.1*B.2-B.1*A.2,A.2*B.2],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_sub_block_polynomial_run P gs values wa.1 wa.2 wb.1 wb.2
          A.1 A.2 B.1 B.2 hRun hLen hA.1 hA.2 hB.1 hB.2
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.sub,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.sub,←hLen,List.getElem?_append]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.1,A.2*B.2],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_mul_pair_block_polynomial_run P gs values wa.1 wb.1 wa.2 wb.2
          A.1 B.1 A.2 B.2 hRun hA.1 hB.1 hA.2 hB.2
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.mul,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.mul,←hLen,List.getElem?_append]
  | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp only [polynomialFractionGateValue,ha,hb,Option.bind_none,Option.bind_some] at hGate
    all_goals try contradiction
    all_goals rename_i A B
    all_goals obtain ⟨wa,hwa,hA⟩ := list_forall_two_lookup_right hRelation ha
    all_goals obtain ⟨wb,hwb,hB⟩ := list_forall_two_lookup_right hRelation hb
    all_goals have he := Option.some.inj hGate
    all_goals subst p
    refine ⟨values++[A.1*B.2,A.2*B.1],?_,⟨_,rfl⟩,?_,?_,?_⟩
    · simpa [compileFractionGate,hwa,hwb] using
        fraction_mul_pair_block_polynomial_run P gs values wa.1 wb.2 wa.2 wb.1
          A.1 B.2 A.2 B.1 hRun hA.1 hB.2 hA.2 hB.1
    · simp [compileFractionGate,hwa,hwb,hLen]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.div,←hLen,List.getElem?_append]
    · simp [compileFractionGate,hwa,hwb,PolynomialFractionPair.div,←hLen,List.getElem?_append]
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma PolynomialFractionPair.add_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.add q).value=p.value+q.value := by
  have hp' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) p.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hp
  have hq' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hq
  simp only [add,value,map_add,map_mul]
  field_simp
  <;> ring

lemma PolynomialFractionPair.sub_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.sub q).value=p.value-q.value := by
  have hp' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) p.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hp
  have hq' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q.2≠0 := by exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).mpr hq
  simp only [sub,value,map_sub,map_mul]
  field_simp
  <;> ring

lemma PolynomialFractionPair.mul_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n) :
    (p.mul q).value=p.value*q.value := by simp only [mul,value,map_mul,div_mul_div_comm]

lemma PolynomialFractionPair.div_value {K : Type} [Field K] {n : ℕ} (p q : PolynomialFractionPair K n) :
    (p.div q).value=p.value/q.value := by
  simp [div,value,map_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma PolynomialFractionPair.value_ne_zero_iff {K : Type} [Field K] {n : ℕ}
    (p : PolynomialFractionPair K n) (hp : p.2≠0) : p.value≠0 ↔ p.1≠0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  constructor
  · intro h hz
    apply h
    simp [value,hz]
  · intro hn
    apply div_ne_zero
    · exact (map_ne_zero_iff _ hinj).mpr hn
    · exact (map_ne_zero_iff _ hinj).mpr hp
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma polynomial_fraction_gate_value_compatible {n : ℕ} (P : CoefficientPresentation) (prior : List (PolynomialFractionPair P.Field n))
    (hden : ∀ p ∈ prior,p.2≠0) (g : ArithmeticGate n)
    (v : CircuitFunctionField P n) (hv : gateValue P (prior.map PolynomialFractionPair.value) g=some v) :
    ∃ p : PolynomialFractionPair P.Field n,polynomialFractionGateValue P prior g=some p ∧ p.2≠0 ∧ p.value=v := by
  classical
  cases g with
  | «variable» i =>
    refine ⟨(MvPolynomial.X i,1),rfl,one_ne_zero,?_⟩
    simpa only [gateValue,Option.some.injEq,PolynomialFractionPair.value,map_one,div_one] using hv
  | «constant» cs =>
    refine ⟨(MvPolynomial.C (P.scalar cs),1),rfl,one_ne_zero,?_⟩
    simpa only [gateValue,Option.some.injEq,PolynomialFractionPair.value,map_one,div_one] using hv
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.add q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (PolynomialFractionPair.add_value p q (hden p (List.mem_of_getElem? ha))
      (hden q (List.mem_of_getElem? hb))).trans hv
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.sub q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (PolynomialFractionPair.sub_value p q (hden p (List.mem_of_getElem? ha))
      (hden q (List.mem_of_getElem? hb))).trans hv
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    refine ⟨p.mul q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) (hden q (List.mem_of_getElem? hb)),?_⟩
    exact (PolynomialFractionPair.mul_value p q).trans hv
  | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,List.getElem?_map,ha,hb] at hv
    rename_i p q
    have hqv : q.value≠0 := hv.1
    have hqn : q.1≠0 := (q.value_ne_zero_iff (hden q (List.mem_of_getElem? hb))).mp hqv
    refine ⟨p.div q,by simp [polynomialFractionGateValue,ha,hb],
      mul_ne_zero (hden p (List.mem_of_getElem? ha)) hqn,?_⟩
    have heq : p.value/q.value=v := hv.2
    exact (PolynomialFractionPair.div_value p q).trans heq

end APSCounting893.Main
end Component_15

section Component_16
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
end Component_16

section Component_17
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
end Component_17

section Component_18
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
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma compile_fraction_gates_correct {n : ℕ} (P : CoefficientPresentation)
    (input gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (values : List (MvPolynomial (Fin n) P.Field))
    (prior : List (PolynomialFractionPair P.Field n))
    (result : List (CircuitFunctionField P n))
    (hFold : input.foldl (circuitValueStep P) (some (prior.map PolynomialFractionPair.value))=
      some result)
    (hDen : ∀ p∈prior,p.2≠0)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hOne : values[0]?=some 1)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧
      values[w.2]?=some q.2) wires prior) :
    ∃ (pairs : List (PolynomialFractionPair P.Field n))
      (out : List (MvPolynomial (Fin n) P.Field)),
      result=pairs.map PolynomialFractionPair.value ∧
      (∀ p∈pairs,p.2≠0) ∧
      gateListPolynomials P (compileFractionGates input gs wires).1=some out ∧
      values <+: out ∧ out.length=(compileFractionGates input gs wires).1.length ∧
      List.Forall₂ (fun w q => out[w.1]?=some q.1 ∧ out[w.2]?=some q.2)
        (compileFractionGates input gs wires).2 pairs := by
  induction input generalizing gs wires values prior result with
  | nil =>
    refine ⟨prior,values,(Option.some.inj hFold).symm,hDen,hRun,⟨[],by simp⟩,hLen,hRelation⟩
  | cons g input ih =>
    cases hGate : gateValue P (prior.map PolynomialFractionPair.value) g with
    | none =>
      have hStep : circuitValueStep P (some (prior.map PolynomialFractionPair.value)) g=none := by
        simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep,circuit_value_fold_none] at hFold
      cases hFold
    | some v =>
      obtain ⟨p,hPairGate,hpDen,hpVal⟩ :=
        polynomial_fraction_gate_value_compatible P prior hDen g v hGate
      obtain ⟨next,hNext,hPrefix,hNextLen,hNum,hDenom⟩ :=
        compile_fraction_gate_polynomial_correct P gs wires values prior g p
          hRun hLen hOne hRelation hPairGate
      have hStep : circuitValueStep P (some (prior.map PolynomialFractionPair.value)) g=
          some ((prior++[p]).map PolynomialFractionPair.value) := by
        simp [circuitValueStep,hGate,hpVal]
      rw [List.foldl_cons,hStep] at hFold
      have hNewDen : ∀ q∈prior++[p],q.2≠0 := by
        intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact hDen q hq
        · have he : q=p := List.mem_singleton.mp hq
          simpa only [he] using hpDen
      have hNewRelation : List.Forall₂
          (fun w q => next[w.1]?=some q.1 ∧ next[w.2]?=some q.2)
          (wires++[(compileFractionGate gs wires g).2]) (prior++[p]) := by
        apply List.rel_append
        · exact hRelation.imp (fun w q h =>
            ⟨prefix_get_some hPrefix h.1,prefix_get_some hPrefix h.2⟩)
        · exact List.Forall₂.cons ⟨hNum,hDenom⟩ List.Forall₂.nil
      obtain ⟨pairs,out,hResult,hPairsDen,hOut,hOutPrefix,hOutLen,hOutRelation⟩ :=
        ih (compileFractionGate gs wires g).1 (wires++[(compileFractionGate gs wires g).2])
          next (prior++[p]) result hFold hNewDen hNext hNextLen
          (prefix_get_some hPrefix hOne) hNewRelation
      exact ⟨pairs,out,hResult,hPairsDen,hOut,hPrefix.trans hOutPrefix,hOutLen,hOutRelation⟩
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
lemma fraction_pair_output_numerator_wire (wires : List (ℕ × ℕ)) (outputs : List ℕ)
    (j : Fin outputs.length) :
    (fractionPairOutputWires wires outputs)[2*j.val]?=
      some ((wires[outputs[j]]?).getD (0,0)).1 := by
  induction outputs with
  | nil => exact Fin.elim0 j
  | cons o outputs ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have he : 2*k.succ.val=(2*k.val+1)+1 := by simp only [Fin.val_succ];omega
      rw [he]
      simpa only [fractionPairOutputWires,List.getElem?_cons_succ,
        List.getElem_cons_succ,Fin.getElem_fin,Fin.val_succ] using ih k
lemma fraction_pair_output_denominator_wire (wires : List (ℕ × ℕ)) (outputs : List ℕ)
    (j : Fin outputs.length) :
    (fractionPairOutputWires wires outputs)[2*j.val+1]?=
      some ((wires[outputs[j]]?).getD (0,0)).2 := by
  induction outputs with
  | nil => exact Fin.elim0 j
  | cons o outputs ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have he : 2*k.succ.val+1=((2*k.val+1)+1)+1 := by simp only [Fin.val_succ];omega
      rw [he]
      simpa only [fractionPairOutputWires,List.getElem?_cons_succ,
        List.getElem_cons_succ,Fin.getElem_fin,Fin.val_succ] using ih k
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_fraction_value {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit P C) (values : List (CircuitFunctionField P n))
    (hv : circuitValues P C=some values) (j : Fin C.outputs.length) :
    algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) (circuitPolynomials P C j)=
      (values[C.outputs[j]]?).getD 0 := by
  classical
  obtain ⟨vs,hvs,hout⟩:=hvalid.2
  have heq : vs=values := Option.some.inj (hvs.symm.trans hv)
  subst vs
  obtain ⟨v,f,hget,hf⟩:=hout C.outputs[j] (List.getElem_mem _)
  let z:=((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  have hz : z=v := by
    dsimp only [z]
    rw [hv]
    change (values[C.outputs[j]]?).getD 0=v
    rw [hget]
    rfl
  have hex : ∃ f : MvPolynomial (Fin n) P.Field,algebraMap _ (CircuitFunctionField P n) f=z :=
    ⟨f,hf.trans hz.symm⟩
  have hh : algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) (circuitPolynomials P C j)=z := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  simpa only [z,hv,Option.getD_some] using hh

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_fraction_pair_polynomial_output {K : Type} [Field K] {n : ℕ}
    (p : PolynomialFractionPair K n) (f : MvPolynomial (Fin n) K) (hp : p.2≠0)
    (h : p.value=algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f) :
    p.1=p.2*f := by
  let α := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hα := IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hden : α p.2≠0 := (map_ne_zero_iff _ hα).mpr hp
  change α p.1/α p.2=α f at h
  have he := (div_eq_iff hden).mp h
  apply hα
  simpa only [map_mul,mul_comm] using he
lemma fraction_circuit_state_correct {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (source : List (CircuitFunctionField P n))
    (hSource : circuitValues P C=some source) :
    let data := compileFractionGates C.gates [.constant [1]] []
    ∃ (pairs : List (PolynomialFractionPair P.Field n))
      (values : List (MvPolynomial (Fin n) P.Field)),
      source=pairs.map PolynomialFractionPair.value ∧
      (∀ p∈pairs,p.2≠0) ∧
      gateListPolynomials P data.1=some values ∧ values.length=data.1.length ∧
      List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧ values[w.2]?=some q.2)
        data.2 pairs := by
  have hRun : gateListPolynomials P (n := n) [.constant [1]]=some [1] := by
    simp [gateListPolynomials,polynomialCircuitStep,polynomialGateValue,scalar_one]
  change C.gates.foldl (circuitValueStep P) (some [])=some source at hSource
  obtain ⟨pairs,values,hValues,hDen,hOut,hPrefix,hLen,hRel⟩ :=
    compile_fraction_gates_correct P C.gates [.constant [1]] [] [1] [] source hSource
      (by simp) hRun rfl rfl List.Forall₂.nil
  exact ⟨pairs,values,hValues,hDen,hOut,hLen,hRel⟩
lemma fraction_pair_output_wires_have_values {α : Type}
    (wires : List (ℕ × ℕ)) (pairs : List (α × α)) (values : List α)
    (outputs : List ℕ)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧
      values[w.2]?=some q.2) wires pairs)
    (hOutputs : ∀ o∈outputs,∃ p,pairs[o]?=some p) :
    ∀ w∈fractionPairOutputWires wires outputs, ∃ v,values[w]?=some v := by
  induction outputs with
  | nil => simp [fractionPairOutputWires]
  | cons o outputs ih =>
    obtain ⟨p,hp⟩ := hOutputs o (by simp)
    obtain ⟨w,hw,hPair⟩ := list_forall_two_lookup_right hRelation hp
    intro z hz
    simp only [fractionPairOutputWires,hw,Option.getD_some,List.mem_cons] at hz
    rcases hz with rfl|rfl|hz
    · exact ⟨_,hPair.1⟩
    · exact ⟨_,hPair.2⟩
    · exact ih (fun j hj => hOutputs j (by simp [hj])) z hz
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
lemma mapped_denominator_product_ne_zero {K : Type} [CommRing K] [IsDomain K]
    (all : List (ℕ × ℕ)) (D : ℕ → K)
    (hD : ∀ p∈all,D p.2≠0) : (all.map (fun p => D p.2)).prod≠0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨p,hp,hz⟩ := List.mem_map.mp h
  exact hD p hp hz
lemma numerator_common_denominator_identity {R : Type} [CommRing R]
    (all : List (ℕ × ℕ)) (N D : ℕ → R) (j : Fin all.length) (f : R)
    (hN : N all[j].1=D all[j].2*f) :
    N all[j].1*((all.eraseIdx j.val).map (fun q => D q.2)).prod=
      (all.map (fun q => D q.2)).prod*f := by
  let ds := all.map (fun q => D q.2)
  have hj : j.val<ds.length := by simpa only [ds,List.length_map] using j.isLt
  have he := List.mul_prod_eraseIdx (l := ds) hj (fun a ha => Commute.all _ _)
  simp only [ds,List.getElem_map,List.eraseIdx_map] at he
  rw [hN]
  calc
    D all[j].2*f*((all.eraseIdx j.val).map (fun q => D q.2)).prod =
      (D all[j].2*((all.eraseIdx j.val).map (fun q => D q.2)).prod)*f := by ring
    _ = _ := by rw [←he];rfl
lemma selected_fraction_wire_polynomials {K : Type} [Field K] {n : ℕ}
    (wires : List (ℕ × ℕ)) (pairs : List (PolynomialFractionPair K n))
    (values : List (MvPolynomial (Fin n) K)) (outputs : List ℕ)
    (hRelation : List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧ values[w.2]?=some q.2) wires pairs)
    (hD : ∀ p∈pairs,p.2≠0) (hOutputs : ∀ o∈outputs,∃ p,pairs[o]?=some p) :
    ∀ w∈outputs.map (fun o => wires[o]?.getD (0,0)),
      ∃ A B,values[w.1]?=some A ∧ values[w.2]?=some B ∧ B≠0 := by
  intro w hw
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hw
  obtain ⟨p,hp⟩ := hOutputs o ho
  obtain ⟨z,hz,hPair⟩ := list_forall_two_lookup_right hRelation hp
  rw [hz,Option.getD_some]
  exact ⟨p.1,p.2,hPair.1,hPair.2,hD p (List.mem_of_getElem? hp)⟩
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma common_denominator_circuit_state_correct {n : ℕ} (P : CoefficientPresentation)
    (all : List (ℕ × ℕ)) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (hOne : values[0]?=some 1)
    (hAll : ∀ w∈all,∃ A B,values[w.1]?=some A ∧ values[w.2]?=some B ∧ B≠0) :
    let N : ℕ → MvPolynomial (Fin n) P.Field := fun w => values[w]?.getD 0
    let D : ℕ → MvPolynomial (Fin n) P.Field := fun w => values[w]?.getD 0
    let Q := (all.map (fun w => D w.2)).prod
    let common := compileWireProduct (all.map Prod.snd) gs 0
    let nums := compileCommonNumerators all (all.zipIdx.map (fun q => (q.2,q.1))) common.1
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P nums.1=some out ∧ values <+: out ∧
      out.length=nums.1.length ∧ out[common.2]?=some Q ∧ Q≠0 ∧
      List.Forall₂ (fun w p => out[w]?=some (N p.2.1 *
        ((all.eraseIdx p.1).map (fun q => D q.2)).prod))
        nums.2 (all.zipIdx.map (fun q => (q.2,q.1))) := by
  dsimp only
  let value : ℕ → MvPolynomial (Fin n) P.Field := fun w => values[w]?.getD 0
  have hNums : ∀ p∈all,values[p.1]?=some (value p.1) := by
    intro p hp
    obtain ⟨A,B,hA,hB,hNonzero⟩ := hAll p hp
    simp only [value,hA,Option.getD_some]
  have hDens : ∀ p∈all,values[p.2]?=some (value p.2) := by
    intro p hp
    obtain ⟨A,B,hA,hB,hNonzero⟩ := hAll p hp
    simp only [value,hB,Option.getD_some]
  have hNonzero : ∀ p∈all,value p.2≠0 := by
    intro p hp
    obtain ⟨A,B,hA,hB,hNonzero⟩ := hAll p hp
    simpa only [value,hB,Option.getD_some] using hNonzero
  have hFactors : ∀ b∈all.map Prod.snd,values[b]?=some (value b) := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact hDens p hp
  obtain ⟨next,hNext,hPrefix,hNextLen,hQ⟩ :=
    compile_wire_product_correct P (all.map Prod.snd) gs values 0 1 value
      hRun hLen hOne hFactors
  have hQ' : next[(compileWireProduct (all.map Prod.snd) gs 0).2]?=
      some ((all.map (fun w => value w.2)).prod) := by
    simpa only [List.map_map,Function.comp_def,one_mul] using hQ
  have hInputs : ∀ p∈all.zipIdx.map (fun q => (q.2,q.1)),
      next[p.2.1]?=some (value p.2.1) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact prefix_get_some hPrefix (hNums q.1 (List.fst_mem_of_mem_zipIdx hq))
  have hDens' : ∀ p∈all,next[p.2]?=some (value p.2) := by
    intro p hp
    exact prefix_get_some hPrefix (hDens p hp)
  obtain ⟨out,hOut,hOutPrefix,hOutLen,hRel⟩ :=
    compile_common_numerators_correct P all (all.zipIdx.map (fun q => (q.2,q.1)))
      (compileWireProduct (all.map Prod.snd) gs 0).1 next value value
        hNext hNextLen hInputs hDens'
  exact ⟨out,hOut,hPrefix.trans hOutPrefix,hOutLen,prefix_get_some hOutPrefix hQ',
    mapped_denominator_product_ne_zero all value hNonzero,hRel⟩
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_fraction_gates_division_free {n : ℕ}
    (input gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (hGs : ∀ g∈gs, match g with | .div _ _ => False | _ => True) :
    ∀ g∈(compileFractionGates input gs wires).1,
      match g with | .div _ _ => False | _ => True := by
  induction input generalizing gs wires with
  | nil => exact hGs
  | cons g input ih =>
    exact ih _ _ (compile_fraction_gate_division_free gs wires g hGs)
lemma compile_fraction_gate_scalar_valid {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ)) (g : ArithmeticGate n)
    (hGs : ∀ h∈gs, match h with | .constant cs => P.ValidScalar cs | _ => True)
    (hG : match g with | .constant cs => P.ValidScalar cs | _ => True) :
    ∀ h∈(compileFractionGate gs wires g).1,
      match h with | .constant cs => P.ValidScalar cs | _ => True := by
  cases g <;> intro h hh
  all_goals simp only [compileFractionGate,List.mem_append,List.mem_cons,List.mem_singleton] at hh
  all_goals aesop
lemma compile_fraction_gates_scalar_valid {n : ℕ} (P : CoefficientPresentation)
    (input gs : List (ArithmeticGate n)) (wires : List (ℕ × ℕ))
    (hGs : ∀ g∈gs, match g with | .constant cs => P.ValidScalar cs | _ => True)
    (hInput : ∀ g∈input, match g with | .constant cs => P.ValidScalar cs | _ => True) :
    ∀ g∈(compileFractionGates input gs wires).1,
      match g with | .constant cs => P.ValidScalar cs | _ => True := by
  induction input generalizing gs wires with
  | nil => exact hGs
  | cons g input ih =>
    exact ih _ _ (compile_fraction_gate_scalar_valid P gs wires g hGs
      (hInput g (by simp))) (fun h hh => hInput h (by simp [hh]))
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma common_denominator_circuit_gate_predicates {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n)
    (hValid : ∀ g∈C.gates,match g with | .constant cs => P.ValidScalar cs | _ => True) :
    (∀ g∈(commonDenominatorCircuit C).gates,
      match g with | .constant cs => P.ValidScalar cs | _ => True) ∧
    (∀ g∈(commonDenominatorCircuit C).gates,
      match g with | .div _ _ => False | _ => True) := by
  let B := commonDenominatorCircuit C
  let data := compileFractionGates C.gates [.constant [1]] []
  let all := C.outputs.map (fun o => data.2[o]?.getD (0,0))
  let common := compileWireProduct (all.map Prod.snd) data.1 0
  let inputs := all.zipIdx.map (fun q => (q.2,q.1))
  let Good : ArithmeticGate n → Prop := fun g => match g with
    | .constant cs => P.ValidScalar cs
    | .div _ _ => False
    | _ => True
  have hBaseNoDiv := compile_fraction_gates_division_free C.gates [.constant [1]] []
    (by simp)
  have hBaseScalar := compile_fraction_gates_scalar_valid P C.gates [.constant [1]] []
    (by simp [valid_scalar_one]) hValid
  have hBaseGood : ∀ g∈data.1,Good g := by
    intro g hg
    cases g with
    | constant cs => exact hBaseScalar _ hg
    | div a b => exact hBaseNoDiv _ hg
    | «variable» _ | add _ _ | sub _ _ | mul _ _ => trivial
  have hCommonGood : ∀ g∈common.1,Good g :=
    compile_wire_product_gate_predicate Good (fun _ _ => trivial) _ data.1 0 hBaseGood
  have hGood : ∀ g∈B.gates,Good g :=
    compile_common_numerators_gate_predicate Good (fun _ _ => trivial) all inputs common.1 hCommonGood
  have hNoDiv : ∀ g∈B.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    cases g with
    | div a b => exact hGood _ hg
    | «variable» _ | constant _ | add _ _ | sub _ _ | mul _ _ => trivial
  have hScalar : ∀ g∈B.gates,match g with | .constant cs => P.ValidScalar cs | _ => True := by
    intro g hg
    cases g with
    | constant cs => exact hGood _ hg
    | «variable» _ | div _ _ | add _ _ | sub _ _ | mul _ _ => trivial
  exact ⟨hScalar,hNoDiv⟩
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma common_denominator_circuit_correctness_proof {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let B := commonDenominatorCircuit C
    ValidCircuit P B ∧
      (∀ g∈B.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : B.outputs.length=C.outputs.length+1,
        ∃ Q : MvPolynomial (Fin n) P.Field, Q≠0 ∧
          ∀ j : Fin (C.outputs.length+1),
            circuitPolynomials P B (Fin.cast hCount.symm j)=
              Fin.cases Q (fun i => Q*circuitPolynomials P C i) j := by
  classical
  let B := commonDenominatorCircuit C
  let data := compileFractionGates C.gates [.constant [1]] []
  let all := C.outputs.map (fun o => data.2[o]?.getD (0,0))
  let common := compileWireProduct (all.map Prod.snd) data.1 0
  let inputs := all.zipIdx.map (fun q => (q.2,q.1))
  let nums := compileCommonNumerators all inputs common.1
  obtain ⟨source,hSource,hSourceOutputs⟩ := hValid.2
  have hInitial : gateListPolynomials P (n := n) [.constant [1]]=some [1] := by
    simp [gateListPolynomials,polynomialCircuitStep,polynomialGateValue,scalar_one]
  change C.gates.foldl (circuitValueStep P) (some [])=some source at hSource
  obtain ⟨pairs,values,hValues,hDen,hRun,hPrefix,hLen,hRelation⟩ :=
    compile_fraction_gates_correct P C.gates [.constant [1]] [] [1] [] source
      hSource (by simp) hInitial rfl rfl List.Forall₂.nil
  change gateListPolynomials P data.1=some values at hRun
  change values.length=data.1.length at hLen
  change List.Forall₂ (fun w q => values[w.1]?=some q.1 ∧ values[w.2]?=some q.2)
    data.2 pairs at hRelation
  have hOne : values[0]?=some 1 := prefix_get_some hPrefix rfl
  have hPairOutputs : ∀ o∈C.outputs,∃ p,pairs[o]?=some p := by
    intro o ho
    obtain ⟨v,f,hGet,hPoly⟩ := hSourceOutputs o ho
    rw [hValues,List.getElem?_map] at hGet
    cases hp : pairs[o]? with
    | none => simp [hp] at hGet
    | some p => exact ⟨p,rfl⟩
  have hAll : ∀ w∈all,∃ A D,values[w.1]?=some A ∧ values[w.2]?=some D ∧ D≠0 :=
    selected_fraction_wire_polynomials data.2 pairs values C.outputs hRelation hDen hPairOutputs
  let v : ℕ → MvPolynomial (Fin n) P.Field := fun w => values[w]?.getD 0
  let Q := (all.map (fun w => v w.2)).prod
  obtain ⟨out,hOut,hOutPrefix,hOutLen,hQWire,hQ,hOutRelation⟩ :=
    common_denominator_circuit_state_correct P all data.1 values hRun hLen hOne hAll
  change gateListPolynomials P nums.1=some out at hOut
  change out.length=nums.1.length at hOutLen
  change out[common.2]?=some Q at hQWire
  change Q≠0 at hQ
  change List.Forall₂ (fun (w : ℕ) (p : ℕ × (ℕ × ℕ)) => out[w]?=some (v p.2.1 *
    ((all.eraseIdx p.1).map (fun q => v q.2)).prod)) nums.2 inputs at hOutRelation
  obtain ⟨hScalar,hNoDiv⟩ := common_denominator_circuit_gate_predicates P C hValid.1
  have hOutputs : ∀ o∈B.outputs,∃ p,out[o]?=some p := by
    intro o ho
    change o∈common.2::nums.2 at ho
    rcases List.mem_cons.mp ho with rfl|ho
    · exact ⟨Q,hQWire⟩
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ho
      have hi' : i< inputs.length := by rw [←hOutRelation.length_eq];exact hi
      have hh := hOutRelation.get hi hi'
      exact ⟨_,by simpa only [List.get_eq_getElem,he] using hh⟩
  have hBValid : ValidCircuit P B :=
    valid_circuit_of_polynomial_run P B.gates B.outputs out hOut hNoDiv hScalar hOutputs
  have hFraction := polynomialCircuitValues_fraction P B hNoDiv
  change circuitValues P B=(gateListPolynomials P nums.1).map _ at hFraction
  rw [hOut,Option.map_some] at hFraction
  have hCount : B.outputs.length=C.outputs.length+1 := common_denominator_circuit_output_count C
  refine ⟨hBValid,hNoDiv,hCount,Q,hQ,?_⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [circuitPolynomials_eq_of_polynomial_values P B out hFraction]
    change out[common.2]?.getD 0=Q
    rw [hQWire]
    rfl
  · have hi : i.val<all.length := by simpa only [all,List.length_map] using i.isLt
    have hiInputs : i.val< inputs.length := by
      simpa only [inputs,List.length_map,List.length_zipIdx] using hi
    have hiNums : i.val<nums.2.length := by rw [hOutRelation.length_eq];exact hiInputs
    have hProduct := hOutRelation.get hiNums hiInputs
    simp only [List.get_eq_getElem,inputs,List.getElem_map,List.getElem_zipIdx,
      Nat.zero_add] at hProduct
    obtain ⟨p,hp⟩ := hPairOutputs C.outputs[i] (List.getElem_mem _)
    obtain ⟨w,hw,hWire⟩ := list_forall_two_lookup_right hRelation hp
    have hwNat : data.2[C.outputs[i.val]]?=some w := by
      simpa only [Fin.getElem_fin] using hw
    have hSelected : all[i.val]=w := by
      simp only [all,List.getElem_map,hwNat,Option.getD_some]
    have hpDen := hDen p (List.mem_of_getElem? hp)
    have hc := circuitPolynomials_fraction_value P C hValid source hSource i
    rw [hValues,List.getElem?_map,hp,Option.map_some,Option.getD_some] at hc
    have hNPoly := polynomial_fraction_pair_polynomial_output p _ hpDen hc.symm
    have hN : v all[i.val].1=v all[i.val].2*circuitPolynomials P C i := by
      simpa only [hSelected,v,hWire.1,hWire.2,Option.getD_some] using hNPoly
    have hIdentity := numerator_common_denominator_identity all v v ⟨i.val,hi⟩
      (circuitPolynomials P C i) hN
    rw [circuitPolynomials_eq_of_polynomial_values P B out hFraction]
    change out[nums.2[i.val]]?.getD 0=_
    rw [hProduct]
    exact hIdentity
end APSCounting893.Main
end Component_27

open APSCounting893.Main
theorem solution {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let B := commonDenominatorCircuit C
    ValidCircuit P B ∧
      (∀ g∈B.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : B.outputs.length=C.outputs.length+1,
        ∃ Q : MvPolynomial (Fin n) P.Field, Q≠0 ∧
          ∀ j : Fin (C.outputs.length+1),
            circuitPolynomials P B (Fin.cast hCount.symm j)=
              Fin.cases Q (fun i => Q*circuitPolynomials P C i) j := by
  exact common_denominator_circuit_correctness_proof P C hValid
