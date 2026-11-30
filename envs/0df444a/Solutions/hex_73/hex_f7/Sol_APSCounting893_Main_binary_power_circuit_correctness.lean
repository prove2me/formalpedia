-- Prove2me | solution 1 for APSCounting893.Main.binary_power_circuit_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:32:03.592701+00:00
-- url     : https://prove2.me/submissions/2b04480c-6ba3-41b8-a4ef-9a79df61446b

import Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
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
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma binary_exponent_power_step {M : Type} [CommMonoid M] (x : M) (bit : Bool) (rest : List Bool) :
    x^ofBits (bit::rest)=(if bit then x else 1)*(x*x)^ofBits rest := by
  change x^Nat.bit bit (ofBits rest)=_
  cases bit <;> simp [Nat.bit,pow_add,pow_mul,pow_two,mul_comm]
end APSCounting893.Main
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma binary_power_circuit_fraction_correctness {n : ℕ} (P : CoefficientPresentation)
    (bits : List Bool) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field)) (a b : ℕ)
    (x y : MvPolynomial (Fin n) P.Field)
    (hRun : circuitValues P ⟨gs,[]⟩=
      some (values.map (algebraMap _ (CircuitFunctionField P n))))
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hLen : values.length=gs.length) (ha : values[a]?=some x) (hb : values[b]?=some y) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      circuitValues P ⟨(compileBinaryPowers bits gs a b).1,[]⟩=
        some (out.map (algebraMap _ (CircuitFunctionField P n))) ∧
      values <+: out ∧ out.length=(compileBinaryPowers bits gs a b).1.length ∧
      out[(compileBinaryPowers bits gs a b).2]?=some (x*y^ofBits bits) ∧
      (compileBinaryPowers bits gs a b).1.length ≤ gs.length+2*bits.length := by
  classical
  have hFrac := polynomialCircuitValues_fraction P (⟨gs,[]⟩ : ArithmeticCircuit n) hNoDiv
  have hPoly : gateListPolynomials P gs=some values := by
    change circuitValues P ⟨gs,[]⟩=(gateListPolynomials P gs).map _ at hFrac
    rw [hRun] at hFrac
    cases hValues : gateListPolynomials P gs with
    | none => rw [hValues,Option.map_none] at hFrac;cases hFrac
    | some prior =>
      rw [hValues,Option.map_some] at hFrac
      have hEq := Option.some.inj hFrac
      have hMap : Function.Injective (List.map
          (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) :=
        List.map_injective_iff.mpr (IsFractionRing.injective _ _)
      have he : values=prior := hMap hEq
      subst prior
      rfl
  obtain ⟨out,hOut,hPrefix,hLength,hValue⟩ :=
    compile_binary_powers_correct P bits gs values a b x y hPoly hLen ha hb
  have hNoDivOut : ∀ g∈(compileBinaryPowers bits gs a b).1,
      match g with | .div _ _ => False | _ => True :=
    compile_binary_powers_gate_predicate
      (fun g : ArithmeticGate n => match g with | .div _ _ => False | _ => True)
      (fun _ _ => trivial) bits gs a b hNoDiv
  have hFractionOut := polynomialCircuitValues_fraction P
    (⟨(compileBinaryPowers bits gs a b).1,[]⟩ : ArithmeticCircuit n) hNoDivOut
  change circuitValues P _=(gateListPolynomials P _).map _ at hFractionOut
  rw [hOut,Option.map_some] at hFractionOut
  exact ⟨out,hFractionOut,hPrefix,hLength,hValue,compile_binary_powers_gate_bound bits gs a b⟩
end APSCounting893.Main
end Component_6

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution {n : ℕ} (P : CoefficientPresentation)
    (bits : List Bool) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field)) (a b : ℕ)
    (x y : MvPolynomial (Fin n) P.Field)
    (hRun : circuitValues P ⟨gs,[]⟩=
      some (values.map (algebraMap _ (CircuitFunctionField P n))))
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hLen : values.length=gs.length) (ha : values[a]?=some x) (hb : values[b]?=some y) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      circuitValues P ⟨(compileBinaryPowers bits gs a b).1,[]⟩=
        some (out.map (algebraMap _ (CircuitFunctionField P n))) ∧
      values <+: out ∧ out.length=(compileBinaryPowers bits gs a b).1.length ∧
      out[(compileBinaryPowers bits gs a b).2]?=some (x*y^ofBits bits) ∧
      (compileBinaryPowers bits gs a b).1.length ≤ gs.length+2*bits.length := by
  exact binary_power_circuit_fraction_correctness P bits gs values a b x y hRun hNoDiv hLen ha hb
