-- Prove2me | solution 1 for APSCounting893.Main.prime_field_division_free_integer_lift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:20:48.710893+00:00
-- url     : https://prove2.me/submissions/ae7a3897-9a7e-415f-a000-9e496a51aa76

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Theorems.hex_9c.hex_5f.Thm_APSCounting893_Main_division_free_circuit_validity_characterization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma prime_scalar_integer_lift (p : ℕ) (hp:p.Prime) (cs:List ℚ)
    (hValid:(primeCoefficientPresentation p hp).ValidScalar cs) :
    CoefficientPresentation.rational.ValidScalar cs ∧
      CoefficientPresentation.rational.scalar cs=((cs.headD 0).num:ℚ) ∧
      (primeCoefficientPresentation p hp).scalar cs=
        ((cs.headD 0).num:(primeCoefficientPresentation p hp).Field) := by
  have hLength : cs.length≤1 := by
    exact hValid.1.trans (prime_coefficient_presentation_degree p hp).le
  have hRat : CoefficientPresentation.rational.ValidScalar cs := ⟨hLength,trivial⟩
  cases cs with
  | nil =>
      refine ⟨hRat,?_,?_⟩
      · rw [rational_scalar_eq_head]
        change (0:ℚ)=((0:ℚ).num:ℚ)
        norm_num
      · simp [CoefficientPresentation.scalar,List.headD]
  | cons q qs =>
      have hQs : qs=[] := by
        cases qs with
        | nil=>rfl
        | cons r rs=>simp only [List.length_cons] at hLength;omega
      subst qs
      have hDen : q.den=1 := by
        exact (hValid.2 q (by simp)).1
      have hQ : q=(q.num:ℚ) := by
        have h:=Rat.num_div_den q
        simpa [hDen] using h.symm
      refine ⟨hRat,?_,?_⟩
      · rw [rational_scalar_eq_head]
        change q=(q.num:ℚ)
        exact hQ
      · simp [CoefficientPresentation.scalar,hDen]
end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def integralPolynomialGate {n : ℕ}
    (prior : List (MvPolynomial (Fin n) ℤ)) : ArithmeticGate n →
      Option (MvPolynomial (Fin n) ℤ)
  | .variable i=>some (MvPolynomial.X i)
  | .constant cs=>some (MvPolynomial.C (cs.headD 0).num)
  | .add a b=>do return (←prior[a]?)+(←prior[b]?)
  | .sub a b=>do return (←prior[a]?)-(←prior[b]?)
  | .mul a b=>do return (←prior[a]?)*(←prior[b]?)
  | .div _ _=>none
noncomputable def integralPolynomialStep {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) ℤ))) (g : ArithmeticGate n) :=
  do
    let prior←acc
    let value←integralPolynomialGate prior g
    return prior++[value]
noncomputable def integralPolynomialValues {n : ℕ} (C : ArithmeticCircuit n) :=
  C.gates.foldl integralPolynomialStep (some [])
lemma polynomial_gate_integral_map (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) ℤ)) (g : ArithmeticGate n)
    (hScalar : match g with | .constant cs=>P.scalar cs=((cs.headD 0).num:P.Field) | _=>True) :
    polynomialGateValue P (prior.map (MvPolynomial.map (Int.castRingHom P.Field))) g=
      (integralPolynomialGate prior g).map (MvPolynomial.map (Int.castRingHom P.Field)) := by
  cases g with
  | «variable» i=>simp [polynomialGateValue,integralPolynomialGate]
  | constant cs=>simp [polynomialGateValue,integralPolynomialGate,hScalar]
  | add a b | sub a b | mul a b=>
      cases ha:prior[a]? <;> cases hb:prior[b]? <;>
        simp [polynomialGateValue,integralPolynomialGate,List.getElem?_map,ha,hb]
  | div a b=>rfl
lemma polynomial_circuit_integral_map (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n)
    (hScalar : ∀ g∈C.gates,match g with
      | .constant cs=>P.scalar cs=((cs.headD 0).num:P.Field) | _=>True) :
    polynomialCircuitValues P C=(integralPolynomialValues C).map
      (List.map (MvPolynomial.map (Int.castRingHom P.Field))) := by
  let f := MvPolynomial.map (Int.castRingHom P.Field) (σ:=Fin n)
  have hStep (acc : Option (List (MvPolynomial (Fin n) ℤ))) (g : ArithmeticGate n)
      (hS : match g with | .constant cs=>P.scalar cs=((cs.headD 0).num:P.Field) | _=>True) :
      polynomialCircuitStep P (acc.map (List.map f)) g=
        (integralPolynomialStep acc g).map (List.map f) := by
    cases acc with
    | none=>rfl
    | some prior=>
        change (polynomialGateValue P (prior.map f) g).bind
          (fun value=>some (prior.map f++[value]))=_
        rw [polynomial_gate_integral_map P prior g hS]
        cases hValue:integralPolynomialGate prior g <;>
          simp [integralPolynomialStep,hValue,f]
  have hFold (gs : List (ArithmeticGate n))
      (hS : ∀ g∈gs,match g with
        | .constant cs=>P.scalar cs=((cs.headD 0).num:P.Field) | _=>True)
      (acc : Option (List (MvPolynomial (Fin n) ℤ))) :
      gs.foldl (polynomialCircuitStep P) (acc.map (List.map f))=
        (gs.foldl integralPolynomialStep acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil=>rfl
    | cons g gs ih=>
        rw [List.foldl_cons,List.foldl_cons,hStep acc g (hS g (by simp))]
        exact ih (fun g hg=>hS g (by simp [hg])) _
  exact hFold C.gates hScalar (some [])
lemma chosen_polynomial_integral_map (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid:ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _=>False | _=>True)
    (hScalar : ∀ g∈C.gates,match g with
      | .constant cs=>P.scalar cs=((cs.headD 0).num:P.Field) | _=>True)
    (zs : List (MvPolynomial (Fin n) ℤ)) (hZ:integralPolynomialValues C=some zs)
    (j : Fin C.outputs.length) :
    circuitPolynomials P C j=
      MvPolynomial.map (Int.castRingHom P.Field) ((zs[C.outputs[j]]?).getD 0) := by
  obtain ⟨values,hRun,hChosen⟩ :=
    polynomialCircuitValues_exists_of_valid_divisionFree P C hValid hNoDiv
  have hMap := polynomial_circuit_integral_map P C hScalar
  rw [hRun,hZ,Option.map_some] at hMap
  have hValues := Option.some.inj hMap
  rw [hChosen j,hValues,List.getElem?_map]
  cases hGet:zs[C.outputs[j]]? <;> simp [hGet]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma prime_field_division_free_integer_lift_proof (p : ℕ) (hp:p.Prime)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid:ValidCircuit (primeCoefficientPresentation p hp) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _=>False | _=>True) :
    ValidCircuit CoefficientPresentation.rational C ∧
      ∃ F : Fin C.outputs.length → MvPolynomial (Fin n) ℤ,
        (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
          circuitPolynomials CoefficientPresentation.rational C j) ∧
        (∀ j,MvPolynomial.map (Int.castRingHom (primeCoefficientPresentation p hp).Field) (F j)=
          circuitPolynomials (primeCoefficientPresentation p hp) C j) := by
  classical
  let P := primeCoefficientPresentation p hp
  have hData := (division_free_circuit_validity_characterization P C hNoDiv).mp hValid
  have hRatScalars : ∀ g∈C.gates,match g with
      | .constant cs=>CoefficientPresentation.rational.ValidScalar cs | _=>True := by
    intro g hg
    cases g with
    | constant cs=>exact (prime_scalar_integer_lift p hp cs (hData.1 _ hg)).1
    | «variable» i | add a b | sub a b | mul a b | div a b=>trivial
  have hRatValid : ValidCircuit CoefficientPresentation.rational C :=
    (division_free_circuit_validity_characterization .rational C hNoDiv).mpr
      ⟨hRatScalars,hData.2⟩
  have hPrimeScalar : ∀ g∈C.gates,match g with
      | .constant cs=>P.scalar cs=((cs.headD 0).num:P.Field) | _=>True := by
    intro g hg
    cases g with
    | constant cs=>exact (prime_scalar_integer_lift p hp cs (hData.1 _ hg)).2.2
    | «variable» i | add a b | sub a b | mul a b | div a b=>trivial
  have hRatScalar : ∀ g∈C.gates,match g with
      | .constant cs=>CoefficientPresentation.rational.scalar cs=
        ((cs.headD 0).num:CoefficientPresentation.rational.Field) | _=>True := by
    intro g hg
    cases g with
    | constant cs=>
        have h:=(prime_scalar_integer_lift p hp cs (hData.1 _ hg)).2.1
        change CoefficientPresentation.rational.scalar cs=((cs.headD 0).num:ℚ)
        exact h
    | «variable» i | add a b | sub a b | mul a b | div a b=>trivial
  obtain ⟨values,hRun,hChosen⟩ :=
    polynomialCircuitValues_exists_of_valid_divisionFree P C hValid hNoDiv
  have hMapped := polynomial_circuit_integral_map P C hPrimeScalar
  have hExists : ∃ zs : List (MvPolynomial (Fin n) ℤ),integralPolynomialValues C=some zs := by
    cases hZ:integralPolynomialValues C with
    | none=>simp [hZ,hRun] at hMapped
    | some zs=>exact ⟨zs,rfl⟩
  obtain ⟨zs,hZ⟩ := hExists
  refine ⟨hRatValid,fun j=>(zs[C.outputs[j]]?).getD 0,?_,?_⟩
  · intro j
    have h := chosen_polynomial_integral_map .rational C hRatValid hNoDiv hRatScalar zs hZ j
    change MvPolynomial.map (Int.castRingHom ℚ) ((zs[C.outputs[j]]?).getD 0)=_
    exact h.symm
  · intro j
    exact (chosen_polynomial_integral_map P C hValid hNoDiv hPrimeScalar zs hZ j).symm
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution (p : ℕ) (hp:p.Prime)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid:ValidCircuit (primeCoefficientPresentation p hp) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _=>False | _=>True) :
    ValidCircuit CoefficientPresentation.rational C ∧
      ∃ F : Fin C.outputs.length → MvPolynomial (Fin n) ℤ,
        (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
          circuitPolynomials CoefficientPresentation.rational C j) ∧
        (∀ j,MvPolynomial.map (Int.castRingHom (primeCoefficientPresentation p hp).Field) (F j)=
          circuitPolynomials (primeCoefficientPresentation p hp) C j) := by
  exact prime_field_division_free_integer_lift_proof p hp C hValid hNoDiv

