-- Prove2me | solution 1 for APSCounting893.Main.sparse_circuit_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:42:55.391476+00:00
-- url     : https://prove2.me/submissions/9910128b-527e-40f1-a0ec-be7016f55062

import Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_binary_powers_gate_bound {n : ℕ} (bits : List Bool)
    (gs : List (ArithmeticGate n)) (a b : ℕ) :
    (compileBinaryPowers bits gs a b).1.length ≤ gs.length+2*bits.length := by
  induction bits generalizing gs a b with
  | nil => simp [compileBinaryPowers]
  | cons bit rest ih =>
    cases bit with
    | false =>
      change (compileBinaryPowers rest (gs++[ArithmeticGate.mul b b]) a gs.length).1.length ≤
        gs.length+2*(rest.length+1)
      have h := ih (gs++[ArithmeticGate.mul b b]) a gs.length
      simp only [List.length_append,List.length_singleton] at h
      omega
    | true =>
      change (compileBinaryPowers rest ((gs++[ArithmeticGate.mul a b])++[ArithmeticGate.mul b b])
        gs.length (gs++[ArithmeticGate.mul a b]).length).1.length ≤ gs.length+2*(rest.length+1)
      simp only [List.length_append,List.length_singleton]
      have h := ih ((gs++[ArithmeticGate.mul a b])++[ArithmeticGate.mul b b]) gs.length (gs.length+1)
      simp only [List.length_append,List.length_singleton] at h
      omega
lemma compile_binary_powers_gate_predicate {n : ℕ} (Good : ArithmeticGate n → Prop)
    (hMul : ∀ a b, Good (ArithmeticGate.mul a b)) (bits : List Bool)
    (gs : List (ArithmeticGate n)) (a b : ℕ) (hGood : ∀ g∈gs, Good g) :
    ∀ g∈(compileBinaryPowers bits gs a b).1, Good g := by
  induction bits generalizing gs a b with
  | nil => exact hGood
  | cons bit rest ih =>
    simp only [compileBinaryPowers]
    apply ih
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · by_cases hb : bit=true
      · simp only [hb,if_true] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hGood g hg
        · exact List.mem_singleton.mp hg ▸ hMul a b
      · simp only [hb,if_false] at hg
        exact hGood g hg
    · exact List.mem_singleton.mp hg ▸ hMul b b
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_variable_powers_gate_bound {n : ℕ} (exponent : Fin n → ℕ)
    (vars : List (Fin n)) (gs : List (ArithmeticGate n)) (a : ℕ) :
    (compileVariablePowers exponent vars gs a).1.length ≤
      gs.length+(vars.map (fun i => 1+2*(exponent i).bits.length)).sum := by
  induction vars generalizing gs a with
  | nil => simp [compileVariablePowers]
  | cons i rest ih =>
    let next := compileBinaryPowers (exponent i).bits
      (gs++[ArithmeticGate.variable i]) a gs.length
    have hPow := compile_binary_powers_gate_bound (exponent i).bits
      (gs++[ArithmeticGate.variable i]) a gs.length
    have hTail := ih next.1 next.2
    change (compileVariablePowers exponent rest next.1 next.2).1.length ≤ _
    have hPow' : next.1.length ≤ gs.length+1+2*(exponent i).bits.length := by
      simpa only [next,List.length_append,List.length_singleton] using hPow
    simp only [List.map_cons,List.sum_cons]
    omega
lemma compile_variable_powers_gate_predicate {n : ℕ} (exponent : Fin n → ℕ)
    (Good : ArithmeticGate n → Prop) (hMul : ∀ a b, Good (.mul a b))
    (hVar : ∀ i, Good (.variable i)) (vars : List (Fin n))
    (gs : List (ArithmeticGate n)) (a : ℕ) (hGood : ∀ g∈gs, Good g) :
    ∀ g∈(compileVariablePowers exponent vars gs a).1, Good g := by
  induction vars generalizing gs a with
  | nil => exact hGood
  | cons i rest ih =>
    apply ih
    apply compile_binary_powers_gate_predicate Good hMul
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hGood g hg
    · exact List.mem_singleton.mp hg ▸ hVar i
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_sparse_outputs_count {n : ℕ} (S : SparseSystem n) (gs : List (ArithmeticGate n)) :
    (compileSparseOutputs S gs).2.length=S.length := by
  induction S generalizing gs with
  | nil => rfl
  | cons terms rest ih =>
    simp only [compileSparseOutputs,List.length_cons,ih]
end APSCounting893.Main
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma binary_exponent_power_step {M : Type} [CommMonoid M] (x : M) (bit : Bool) (rest : List Bool) :
    x^ofBits (bit::rest)=(if bit then x else 1)*(x*x)^ofBits rest := by
  change x^Nat.bit bit (ofBits rest)=_
  cases bit <;> simp [Nat.bit,pow_add,pow_mul,pow_two,mul_comm]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma compile_binary_powers_correct {n : ℕ} (P : CoefficientPresentation)
    (bits : List Bool) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field)) (a b : ℕ)
    (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileBinaryPowers bits gs a b).1=some out ∧
      values <+: out ∧ out.length=(compileBinaryPowers bits gs a b).1.length ∧
      out[(compileBinaryPowers bits gs a b).2]?=some (x*y^ofBits bits) := by
  induction bits generalizing gs values a b x y with
  | nil =>
    refine ⟨values,hRun,⟨[],by simp⟩,hLen,?_⟩
    simpa only [compileBinaryPowers,ofBits,List.foldr_nil,pow_zero,mul_one] using ha
  | cons bit rest ih =>
    cases bit with
    | false =>
      let gs' := gs++[ArithmeticGate.mul b b]
      let values' := values++[y*y]
      have hRun' : gateListPolynomials P gs'=some values' :=
        gate_list_append_mul P gs values b b y y hRun hb hb
      have hLen' : values'.length=gs'.length := by simp only [values',gs',List.length_append,List.length_singleton,hLen]
      have hPrefix : values <+: values' := ⟨[y*y],rfl⟩
      have ha' : values'[a]?=some x := prefix_get_some hPrefix ha
      have hb' : values'[gs.length]?=some (y*y) := by
        rw [←hLen]
        exact append_lookup_last values (y*y)
      obtain ⟨out,hOut,hPrefixOut,hLenOut,hValue⟩ :=
        ih gs' values' a gs.length x (y*y) hRun' hLen' ha' hb'
      refine ⟨out,hOut,hPrefix.trans hPrefixOut,hLenOut,?_⟩
      change out[(compileBinaryPowers rest gs' a gs.length).2]?=
        some (x*y^ofBits (false::rest))
      simpa only [binary_exponent_power_step,Bool.false_eq_true,if_false,one_mul] using hValue
    | true =>
      let gsM := gs++[ArithmeticGate.mul a b]
      let valuesM := values++[x*y]
      have hRunM : gateListPolynomials P gsM=some valuesM :=
        gate_list_append_mul P gs values a b x y hRun ha hb
      have hLenM : valuesM.length=gsM.length := by simp only [valuesM,gsM,List.length_append,List.length_singleton,hLen]
      have hPrefixM : values <+: valuesM := ⟨[x*y],rfl⟩
      have haM : valuesM[gs.length]?=some (x*y) := by
        rw [←hLen]
        exact append_lookup_last values (x*y)
      have hbM : valuesM[b]?=some y := prefix_get_some hPrefixM hb
      let gsS := gsM++[ArithmeticGate.mul b b]
      let valuesS := valuesM++[y*y]
      have hRunS : gateListPolynomials P gsS=some valuesS :=
        gate_list_append_mul P gsM valuesM b b y y hRunM hbM hbM
      have hLenS : valuesS.length=gsS.length := by simp only [valuesS,gsS,List.length_append,List.length_singleton,hLenM]
      have hPrefixS : valuesM <+: valuesS := ⟨[y*y],rfl⟩
      have haS : valuesS[gs.length]?=some (x*y) := prefix_get_some hPrefixS haM
      have hbS : valuesS[gsM.length]?=some (y*y) := by
        rw [←hLenM]
        exact append_lookup_last valuesM (y*y)
      obtain ⟨out,hOut,hPrefixOut,hLenOut,hValue⟩ :=
        ih gsS valuesS gs.length gsM.length (x*y) (y*y) hRunS hLenS haS hbS
      refine ⟨out,hOut,hPrefixM.trans (hPrefixS.trans hPrefixOut),hLenOut,?_⟩
      change out[(compileBinaryPowers rest gsS gs.length gsM.length).2]?=
        some (x*y^ofBits (true::rest))
      simpa only [binary_exponent_power_step,if_true,mul_assoc] using hValue
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma compile_variable_powers_correct {n : ℕ} (P : CoefficientPresentation)
    (exponent : Fin n → ℕ) (vars : List (Fin n))
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a : ℕ) (x : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some x) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileVariablePowers exponent vars gs a).1=some out ∧
      values <+: out ∧ out.length=(compileVariablePowers exponent vars gs a).1.length ∧
      out[(compileVariablePowers exponent vars gs a).2]?=
        some (x*(vars.map (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) P.Field)^exponent i)).prod) := by
  induction vars generalizing gs values a x with
  | nil =>
    refine ⟨values,hRun,⟨[],by simp⟩,hLen,?_⟩
    simpa only [compileVariablePowers,List.map_nil,List.prod_nil,mul_one] using ha
  | cons i rest ih =>
    let gsV := gs++[ArithmeticGate.variable i]
    let valuesV := values++[MvPolynomial.X i]
    have hRunV : gateListPolynomials P gsV=some valuesV :=
      gate_list_append_variable P gs values i hRun
    have hLenV : valuesV.length=gsV.length := by simp only [valuesV,gsV,List.length_append,List.length_singleton,hLen]
    have hPrefixV : values <+: valuesV := ⟨[MvPolynomial.X i],rfl⟩
    have haV : valuesV[a]?=some x := prefix_get_some hPrefixV ha
    have hbV : valuesV[gs.length]?=some (MvPolynomial.X i) := by
      rw [←hLen]
      exact append_lookup_last values (MvPolynomial.X i)
    let next := compileBinaryPowers (exponent i).bits gsV a gs.length
    obtain ⟨valuesPow,hRunPow,hPrefixPow,hLenPow,hValuePow⟩ :=
      compile_binary_powers_correct P (exponent i).bits gsV valuesV a gs.length x
        (MvPolynomial.X i) hRunV hLenV haV hbV
    have hBits : ofBits (exponent i).bits=exponent i := Nat.foldr_bit_bits _
    rw [hBits] at hValuePow
    obtain ⟨out,hOut,hPrefixOut,hLenOut,hValue⟩ :=
      ih next.1 valuesPow next.2 (x*(MvPolynomial.X i)^exponent i)
        hRunPow hLenPow hValuePow
    refine ⟨out,hOut,hPrefixV.trans (hPrefixPow.trans hPrefixOut),hLenOut,?_⟩
    change out[(compileVariablePowers exponent rest next.1 next.2).2]?=_
    simpa only [List.map_cons,List.prod_cons,mul_assoc] using hValue
lemma compile_sparse_term_correct {n : ℕ} (P : CoefficientPresentation)
    (term : SparseTerm n) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileSparseTerm term gs).1=some out ∧
      values <+: out ∧ out.length=(compileSparseTerm term gs).1.length ∧
      out[(compileSparseTerm term gs).2]?=
        some (MvPolynomial.C (P.scalar term.coefficient)*
          ∏ i : Fin n, MvPolynomial.X i^term.exponent i) := by
  let gsC := gs++[ArithmeticGate.constant term.coefficient]
  let valuesC := values++[MvPolynomial.C (P.scalar term.coefficient)]
  have hRunC : gateListPolynomials P gsC=some valuesC :=
    gate_list_append_constant P gs values term.coefficient hRun
  have hLenC : valuesC.length=gsC.length := by simp only [valuesC,gsC,List.length_append,List.length_singleton,hLen]
  have hPrefixC : values <+: valuesC := ⟨[MvPolynomial.C (P.scalar term.coefficient)],rfl⟩
  have hAcc : valuesC[gs.length]?=some (MvPolynomial.C (P.scalar term.coefficient)) := by
    rw [←hLen]
    exact append_lookup_last values _
  obtain ⟨out,hOut,hPrefix,hLength,hValue⟩ := compile_variable_powers_correct P term.exponent
    (List.ofFn id) gsC valuesC gs.length _ hRunC hLenC hAcc
  refine ⟨out,hOut,hPrefixC.trans hPrefix,hLength,?_⟩
  simpa only [compileSparseTerm,gsC,List.map_ofFn,Function.comp_def,id_eq,List.prod_ofFn] using hValue
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def sparseTermValue (P : CoefficientPresentation) {n : ℕ}
    (term : SparseTerm n) : MvPolynomial (Fin n) P.Field :=
  MvPolynomial.C (P.scalar term.coefficient)*∏ i : Fin n, MvPolynomial.X i^term.exponent i
lemma compile_sparse_terms_correct {n : ℕ} (P : CoefficientPresentation)
    (terms : List (SparseTerm n)) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field)) (a : ℕ)
    (x : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length)
    (ha : values[a]?=some x) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileSparseTerms terms gs a).1=some out ∧
      values <+: out ∧ out.length=(compileSparseTerms terms gs a).1.length ∧
      out[(compileSparseTerms terms gs a).2]?=
        some (terms.foldl (fun f term => f+sparseTermValue P term) x) := by
  induction terms generalizing gs values a x with
  | nil => exact ⟨values,hRun,⟨[],by simp⟩,hLen,ha⟩
  | cons term rest ih =>
    let next := compileSparseTerm term gs
    obtain ⟨valuesTerm,hRunTerm,hPrefixTerm,hLenTerm,hValueTerm⟩ :=
      compile_sparse_term_correct P term gs values hRun hLen
    change valuesTerm.length=next.1.length at hLenTerm
    have haTerm : valuesTerm[a]?=some x := prefix_get_some hPrefixTerm ha
    let gsAdd := next.1++[ArithmeticGate.add a next.2]
    let valuesAdd := valuesTerm++[x+sparseTermValue P term]
    have hRunAdd : gateListPolynomials P gsAdd=some valuesAdd :=
      gate_list_append_add P next.1 valuesTerm a next.2 x (sparseTermValue P term)
        hRunTerm haTerm hValueTerm
    have hLenAdd : valuesAdd.length=gsAdd.length := by
      simp only [valuesAdd,gsAdd,List.length_append,List.length_singleton,hLenTerm]
    have hPrefixAdd : valuesTerm <+: valuesAdd := ⟨[x+sparseTermValue P term],rfl⟩
    have hValueAdd : valuesAdd[next.1.length]?=some (x+sparseTermValue P term) := by
      rw [←hLenTerm]
      exact append_lookup_last valuesTerm _
    obtain ⟨out,hOut,hPrefixOut,hLenOut,hValue⟩ :=
      ih gsAdd valuesAdd next.1.length (x+sparseTermValue P term) hRunAdd hLenAdd hValueAdd
    refine ⟨out,hOut,hPrefixTerm.trans (hPrefixAdd.trans hPrefixOut),hLenOut,?_⟩
    exact hValue
lemma coefficient_scalar_nil (P : CoefficientPresentation) : P.scalar []=0 := by
  simp [CoefficientPresentation.scalar]
lemma coefficient_valid_scalar_nil (P : CoefficientPresentation) : P.ValidScalar [] := by
  cases P <;> simp [CoefficientPresentation.ValidScalar]
lemma compile_sparse_output_correct {n : ℕ} (P : CoefficientPresentation)
    (terms : List (SparseTerm n)) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileSparseOutput terms gs).1=some out ∧
      values <+: out ∧ out.length=(compileSparseOutput terms gs).1.length ∧
      out[(compileSparseOutput terms gs).2]?=
        some (terms.foldl (fun f term => f+sparseTermValue P term) 0) := by
  let gsZero := gs++[ArithmeticGate.constant []]
  let valuesZero := values++[0]
  have hRunZero : gateListPolynomials P gsZero=some valuesZero := by
    simpa only [coefficient_scalar_nil,map_zero] using
      gate_list_append_constant P gs values [] hRun
  have hLenZero : valuesZero.length=gsZero.length := by
    simp only [valuesZero,gsZero,List.length_append,List.length_singleton,hLen]
  have hPrefixZero : values <+: valuesZero := ⟨[0],rfl⟩
  have hValueZero : valuesZero[gs.length]?=some 0 := by
    rw [←hLen]
    exact append_lookup_last values 0
  obtain ⟨out,hOut,hPrefix,hLength,hValue⟩ :=
    compile_sparse_terms_correct P terms gsZero valuesZero gs.length 0 hRunZero hLenZero hValueZero
  exact ⟨out,hOut,hPrefixZero.trans hPrefix,hLength,hValue⟩
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma compile_sparse_outputs_correct {n : ℕ} (P : CoefficientPresentation)
    (S : SparseSystem n) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values) (hLen : values.length=gs.length) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P (compileSparseOutputs S gs).1=some out ∧
      values <+: out ∧ out.length=(compileSparseOutputs S gs).1.length ∧
      List.Forall₂ (fun wire p => out[wire]?=some p) (compileSparseOutputs S gs).2
        (S.map (fun terms => terms.foldl (fun f term => f+sparseTermValue P term) 0)) := by
  induction S generalizing gs values with
  | nil => exact ⟨values,hRun,⟨[],by simp⟩,hLen,.nil⟩
  | cons terms rest ih =>
    let next := compileSparseOutput terms gs
    obtain ⟨valuesHead,hRunHead,hPrefixHead,hLenHead,hValueHead⟩ :=
      compile_sparse_output_correct P terms gs values hRun hLen
    obtain ⟨out,hOut,hPrefixOut,hLenOut,hRelation⟩ :=
      ih next.1 valuesHead hRunHead hLenHead
    refine ⟨out,hOut,hPrefixHead.trans hPrefixOut,hLenOut,?_⟩
    exact .cons (prefix_get_some hPrefixOut hValueHead) hRelation
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma compile_sparse_term_gate_predicate {n : ℕ} (Good : ArithmeticGate n → Prop)
    (hMul : ∀ a b, Good (.mul a b)) (hVar : ∀ i, Good (.variable i))
    (term : SparseTerm n) (gs : List (ArithmeticGate n))
    (hGood : ∀ g∈gs, Good g) (hTerm : Good (.constant term.coefficient)) :
    ∀ g∈(compileSparseTerm term gs).1, Good g := by
  apply compile_variable_powers_gate_predicate term.exponent Good hMul hVar
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hGood g hg
  · exact List.mem_singleton.mp hg ▸ hTerm
lemma compile_sparse_terms_gate_predicate {n : ℕ} (Good : ArithmeticGate n → Prop)
    (hMul : ∀ a b, Good (.mul a b)) (hVar : ∀ i, Good (.variable i))
    (hAdd : ∀ a b, Good (.add a b))
    (terms : List (SparseTerm n)) (hTerms : ∀ t∈terms, Good (.constant t.coefficient))
    (gs : List (ArithmeticGate n)) (a : ℕ) (hGood : ∀ g∈gs, Good g) :
    ∀ g∈(compileSparseTerms terms gs a).1, Good g := by
  induction terms generalizing gs a with
  | nil => exact hGood
  | cons term rest ih =>
    apply ih (fun t ht => hTerms t (by simp [ht]))
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact compile_sparse_term_gate_predicate Good hMul hVar term gs hGood
        (hTerms term (by simp)) g hg
    · exact List.mem_singleton.mp hg ▸ hAdd _ _
lemma compile_sparse_output_gate_predicate {n : ℕ} (Good : ArithmeticGate n → Prop)
    (hMul : ∀ a b, Good (.mul a b)) (hVar : ∀ i, Good (.variable i))
    (hAdd : ∀ a b, Good (.add a b)) (hZero : Good (.constant []))
    (terms : List (SparseTerm n)) (hTerms : ∀ t∈terms, Good (.constant t.coefficient))
    (gs : List (ArithmeticGate n)) (hGood : ∀ g∈gs, Good g) :
    ∀ g∈(compileSparseOutput terms gs).1, Good g := by
  apply compile_sparse_terms_gate_predicate Good hMul hVar hAdd terms hTerms
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hGood g hg
  · exact List.mem_singleton.mp hg ▸ hZero
lemma compile_sparse_outputs_gate_predicate {n : ℕ} (Good : ArithmeticGate n → Prop)
    (hMul : ∀ a b, Good (.mul a b)) (hVar : ∀ i, Good (.variable i))
    (hAdd : ∀ a b, Good (.add a b)) (hZero : Good (.constant []))
    (S : SparseSystem n) (hS : ∀ terms∈S, ∀ t∈terms, Good (.constant t.coefficient))
    (gs : List (ArithmeticGate n)) (hGood : ∀ g∈gs, Good g) :
    ∀ g∈(compileSparseOutputs S gs).1, Good g := by
  induction S generalizing gs with
  | nil => exact hGood
  | cons terms rest ih =>
    apply ih (fun terms ht => hS terms (by simp [ht]))
    exact compile_sparse_output_gate_predicate Good hMul hVar hAdd hZero terms
      (hS terms (by simp)) gs hGood
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma sparse_to_arithmetic_circuit_spec {n : ℕ} (P : CoefficientPresentation)
    (S : SparseSystem n) (hS : validSparse P S) :
    let C := sparseToArithmeticCircuit S
    ValidCircuit P C ∧
      (∀ g∈C.gates, match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : C.outputs.length=S.length,
        ∀ j : Fin S.length,
          circuitPolynomials P C (Fin.cast hCount.symm j)=sparsePolynomials P S j := by
  classical
  let C := sparseToArithmeticCircuit S
  obtain ⟨values,hRun,hPrefix,hLen,hRelation⟩ :=
    compile_sparse_outputs_correct P S [] [] rfl rfl
  change gateListPolynomials P C.gates=some values at hRun
  change List.Forall₂ (fun wire p => values[wire]?=some p) C.outputs
    (S.map (fun terms => terms.foldl (fun f term => f+sparseTermValue P term) 0)) at hRelation
  let Good : ArithmeticGate n → Prop := fun g => match g with
    | .constant cs => P.ValidScalar cs
    | .div _ _ => False
    | _ => True
  have hGood : ∀ g∈C.gates, Good g :=
    compile_sparse_outputs_gate_predicate Good (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (coefficient_valid_scalar_nil P) S
      (fun terms ht t hterm => hS terms ht t hterm) [] (by simp)
  have hNoDiv : ∀ g∈C.gates, match g with | .div _ _ => False | _ => True := by
    intro g hg
    cases g with
    | div a b => exact hGood _ hg
    | «variable» _ | constant _ | add _ _ | sub _ _ | mul _ _ => trivial
  have hScalar : ∀ g∈C.gates, match g with | .constant cs => P.ValidScalar cs | _ => True := by
    intro g hg
    cases g with
    | constant cs => exact hGood _ hg
    | «variable» _ | div _ _ | add _ _ | sub _ _ | mul _ _ => trivial
  have hOutput : ∀ o∈C.outputs, ∃ v, values[o]?=some v := by
    intro o ho
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ho
    have hi' : i < (S.map (fun terms => terms.foldl (fun f term => f+sparseTermValue P term) 0)).length := by
      rw [←hRelation.length_eq]
      exact hi
    exact ⟨_,by simpa only [List.get_eq_getElem,he] using hRelation.get hi hi'⟩
  have hValid : ValidCircuit P C :=
    valid_circuit_of_polynomial_run P C.gates C.outputs values hRun hNoDiv hScalar hOutput
  have hFraction := polynomialCircuitValues_fraction P C hNoDiv
  change circuitValues P C=(gateListPolynomials P C.gates).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  have hCount : C.outputs.length=S.length := compile_sparse_outputs_count S []
  refine ⟨hValid,hNoDiv,hCount,?_⟩
  intro j
  rw [circuitPolynomials_eq_of_polynomial_values P C values hFraction]
  have hi : j.val < C.outputs.length := by rw [hCount];exact j.isLt
  have hj : j.val < (S.map (fun terms => terms.foldl (fun f term => f+sparseTermValue P term) 0)).length := by
    simpa only [List.length_map] using j.isLt
  have hValue := hRelation.get hi hj
  simp only [List.get_eq_getElem] at hValue
  change values[C.outputs[j.val]]?=some _ at hValue
  change values[C.outputs[j.val]]?.getD 0=sparsePolynomials P S j
  rw [hValue]
  simp only [Option.getD_some,List.getElem_map,sparsePolynomials,sparseTermValue,Fin.getElem_fin]
lemma polynomialAPS_cast_outputs (P : CoefficientPresentation) {n m k : ℕ}
    (F : Fin m → MvPolynomial (Fin n) P.Field) (h : m=k) :
    PolynomialAPS P (fun j : Fin k => F (Fin.cast h.symm j)) ↔ PolynomialAPS P F := by
  subst k
  rfl
lemma sparse_to_arithmetic_circuit_aps {n : ℕ} (P : CoefficientPresentation)
    (S : SparseSystem n) (hS : validSparse P S) :
    PolynomialAPS P (circuitPolynomials P (sparseToArithmeticCircuit S)) ↔
      PolynomialAPS P (sparsePolynomials P S) := by
  obtain ⟨hValid,hNoDiv,hCount,hPolys⟩ := sparse_to_arithmetic_circuit_spec P S hS
  have hFamily := funext hPolys
  have hCast := polynomialAPS_cast_outputs P
    (circuitPolynomials P (sparseToArithmeticCircuit S)) hCount
  rw [hFamily] at hCast
  exact hCast.symm
end APSCounting893.Main
end Component_12

open APSCounting893.Main
theorem solution {n : ℕ}
    (P : CoefficientPresentation) (S : SparseSystem n) (hS : validSparse P S) :
    let C := sparseToArithmeticCircuit S
    ValidCircuit P C ∧
      (∀ g∈C.gates, match g with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS P (circuitPolynomials P C) ↔ PolynomialAPS P (sparsePolynomials P S)) ∧
      ∃ hCount : C.outputs.length=S.length,
        ∀ j : Fin S.length,
          circuitPolynomials P C (Fin.cast hCount.symm j)=sparsePolynomials P S j := by
  obtain ⟨hValid,hDiv,hCount,hPolys⟩ := sparse_to_arithmetic_circuit_spec P S hS
  exact ⟨hValid,hDiv,sparse_to_arithmetic_circuit_aps P S hS,hCount,hPolys⟩
