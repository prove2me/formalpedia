-- Prove2me | solution 1 for APSCounting893.Main.weighted_parameter_circuit_correctness_over
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:06:00.484644+00:00
-- url     : https://prove2.me/submissions/a73fb61d-9210-4229-af5c-96f7e5540cbb

import Definitions.hex_de.hex_d2.Def_APSCounting893_Main_CircuitInputOutputs
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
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
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma foldl_add_mapped_sum {α R : Type} [AddMonoid R] (f : α → R) (l : List α) (x : R) :
    l.foldl (fun s a => s+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma variable_basis_product {n : ℕ} (j : Fin n) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then 1 else 0))=
      MvPolynomial.X j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma rational_affine_sparse_valid {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    validSparse .rational (rationalAffineSparse a b) := by
  intro terms hTerms term hTerm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hTerms
  rcases List.mem_cons.mp hTerm with rfl|hTerm
  · simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerm
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma rational_affine_sparse_polynomials {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ)
    (j : Fin m) :
    sparsePolynomials .rational (rationalAffineSparse a b)
      (Fin.cast (rational_affine_sparse_length a b).symm j)=
      MvPolynomial.C (b j)+∑ i : Fin n,MvPolynomial.C (a (j,i))*MvPolynomial.X i := by
  have hGet : (rationalAffineSparse a b)[Fin.cast (rational_affine_sparse_length a b).symm j]=
      ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
        List.ofFn (fun i : Fin n =>
          ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)) := by
    simp only [rationalAffineSparse,Fin.getElem_fin,List.getElem_ofFn]
    rfl
  unfold sparsePolynomials
  rw [hGet,foldl_add_mapped_sum]
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,rational_scalar_eq_head,
    List.headD_cons,pow_zero,Finset.prod_const_one,mul_one,zero_add,Function.comp_def]
  change MvPolynomial.C (b j)+
    ∑ i : Fin n,MvPolynomial.C (a (j,i))*
      (∏ k : Fin n,(MvPolynomial.X k : MvPolynomial (Fin n) ℚ)^(if k=i then 1 else 0))=_
  simp only [variable_basis_product]
  rfl
end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_basis_power_product_over {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (k : ℕ) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) R)^(if i=j then k else 0))=
      MvPolynomial.X j^k := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma power_basis_sparse_polynomial_over (Q : CoefficientPresentation) {n : ℕ} (cs : List ℚ) (j : Fin n) :
    @Eq (MvPolynomial (Fin n) Q.Field)
      ((powerBasisSparse cs j).foldl (fun f term =>
      f+MvPolynomial.C (R:=Q.Field) (Q.scalar term.coefficient)*
        ∏ i : Fin n,MvPolynomial.X i^term.exponent i) 0)
      (
      ∑ k : Fin cs.length,MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,powerBasisSparse,List.map_ofFn,List.sum_ofFn,
    ]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun q => MvPolynomial.C (Q.scalar [cs[k]])*q) (variable_basis_power_product_over j k.val)
lemma coefficient_parameter_sparse_polynomial_over (Q : CoefficientPresentation) (n : ℕ) (labels : List (List ℚ))
    (i : Fin (n+(labels.length+1))) :
    @Eq (MvPolynomial (Fin (n+1)) Q.Field)
      (sparsePolynomials Q (coefficientParameterSparse n labels)
      (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))
      (
      Fin.addCases (fun k : Fin n => MvPolynomial.X k.castSucc)
        (fun k : Fin (labels.length+1) =>
          let cs := ((labels[k.val]?).getD [])
          ∑ r : Fin cs.length,MvPolynomial.C (Q.scalar [cs[r]])*MvPolynomial.X (Fin.last n)^r.val) i) := by
  classical
  have hGet : (coefficientParameterSparse n labels)[Fin.cast (coefficient_parameter_sparse_length n labels).symm i]=
      Fin.addCases
        (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
        (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i := by
    simp only [coefficientParameterSparse,Fin.getElem_fin,Fin.val_cast,List.getElem_ofFn]
  unfold sparsePolynomials
  rw [hGet]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,List.foldl_cons,List.foldl_nil,zero_add]
    change (MvPolynomial.C (Q.scalar [1]) : MvPolynomial (Fin (n+1)) Q.Field)*
      (∏ k : Fin (n+1),(MvPolynomial.X k : MvPolynomial (Fin (n+1)) Q.Field)^
        (if k=i.castSucc then 1 else 0))=(MvPolynomial.X i.castSucc : MvPolynomial (Fin (n+1)) Q.Field)
    rw [scalar_one,MvPolynomial.C_1,one_mul]
    simpa only [pow_one] using (variable_basis_power_product_over (R:=Q.Field) i.castSucc 1)
  · simp only [Fin.addCases_right]
    convert power_basis_sparse_polynomial_over Q ((labels[k.val]?).getD []) (Fin.last n) using 1 <;> rfl
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_two_basis_power_product_over {R : Type} [CommRing R] {r : ℕ} (j i : Fin r) (k E : ℕ) :
    (∏ v : Fin r,(MvPolynomial.X v : MvPolynomial (Fin r) R)^
      ((if v=j then k else 0)+(if v=i then E else 0)))=
      MvPolynomial.X j^k*MvPolynomial.X i^E := by
  classical
  simp only [pow_add,Finset.prod_mul_distrib,variable_basis_power_product_over]
lemma weighted_power_basis_sparse_polynomial_over (Q : CoefficientPresentation) {r : ℕ} (cs : List ℚ) (j i : Fin r) (E : ℕ) :
    @Eq (MvPolynomial (Fin r) Q.Field)
      ((weightedPowerBasisSparse cs j i E).foldl
        (fun q t => q+MvPolynomial.C (R:=Q.Field) (Q.scalar t.coefficient)*
          ∏ v : Fin r,MvPolynomial.X v^t.exponent v) 0)
      ((∑ k : Fin cs.length,MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val)*MvPolynomial.X i^E) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,weightedPowerBasisSparse,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [variable_two_basis_power_product_over,mul_assoc]
lemma polynomial_coordinate_list_sum_over (Q : CoefficientPresentation)
    (f : Polynomial Q.Field) (cs : List ℚ)
    (hLength : cs.length=f.natDegree+1)
    (hCoefficients : ∀ k : Fin cs.length,Q.scalar [cs[k]]=f.coeff k.val)
    {r : ℕ} (j : Fin r) :
    (∑ k : Fin cs.length,
      MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val)=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) f := by
  classical
  have hLeft : (∑ k : Fin cs.length,
      (MvPolynomial.C (Q.scalar [cs[k]]) : MvPolynomial (Fin r) Q.Field)*MvPolynomial.X j^k.val)=
      ∑ k : Fin cs.length,MvPolynomial.C (f.coeff k.val)*MvPolynomial.X j^k.val := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hCoefficients]
  rw [hLeft]
  have hSum := (Finset.sum_range (n:=cs.length)
    (fun k : ℕ => (MvPolynomial.C (f.coeff k) : MvPolynomial (Fin r) Q.Field)*MvPolynomial.X j^k)).symm
  rw [hSum,hLength]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_pow,Polynomial.eval₂_X]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma power_basis_sparse_valid_over (Q : CoefficientPresentation) {r : ℕ}
    (cs : List ℚ) (j : Fin r) (hcs : ∀ q∈cs,Q.ValidScalar [q]) :
    ∀ t∈powerBasisSparse cs j,Q.ValidScalar t.coefficient := by
  intro t ht
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
  exact hcs _ (List.getElem_mem _)
lemma weighted_power_basis_sparse_valid_over (Q : CoefficientPresentation) {r : ℕ}
    (cs : List ℚ) (j i : Fin r) (E : ℕ) (hcs : ∀ q∈cs,Q.ValidScalar [q]) :
    ∀ t∈weightedPowerBasisSparse cs j i E,Q.ValidScalar t.coefficient := by
  intro t ht
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
  exact hcs _ (List.getElem_mem _)
lemma weighted_output_sparse_valid_over (Q : CoefficientPresentation) (m r : ℕ) (cs : List ℚ) (j : Fin r) (E : ℕ) (hcs : ∀ q∈cs,Q.ValidScalar [q]) :
    validSparse Q (weightedOutputSparse m r cs j E) := by
  intro terms hTerms
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hTerms
  change ∀ t : SparseTerm (m+r),t∈(Fin.addCases
    (fun k : Fin m => [{coefficient := [1],exponent := fun v => if v=Fin.castAdd r k then 1 else 0}])
    (Fin.addCases (fun _ : Fin 1 => powerBasisSparse cs (Fin.natAdd m j))
      (fun i : Fin r => weightedPowerBasisSparse cs (Fin.natAdd m j) (Fin.natAdd m i) E)) k :
        List (SparseTerm (m+r))) → Q.ValidScalar t.coefficient
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · intro t ht
    simp only [Fin.addCases_left,List.mem_singleton] at ht
    subst t
    exact valid_scalar_one Q
  · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · intro t ht
      simp only [Fin.addCases_right,Fin.addCases_left] at ht
      exact power_basis_sparse_valid_over Q _ _ hcs t ht
    · intro t ht
      simp only [Fin.addCases_right] at ht
      exact weighted_power_basis_sparse_valid_over Q _ _ _ _ hcs t ht
lemma weighted_output_sparse_polynomial_over (Q : CoefficientPresentation) (m r : ℕ)
    (f : Polynomial Q.Field) (cs : List ℚ) (hLength : cs.length=f.natDegree+1)
    (hCoord : ∀ k : Fin cs.length,Q.scalar [cs[k]]=f.coeff k.val)
    (j : Fin r) (E : ℕ)
    (k : Fin (m+(1+r))) :
    @Eq (MvPolynomial (Fin (m+r)) Q.Field)
      (sparsePolynomials Q (weightedOutputSparse m r cs j E)
        (Fin.cast (weighted_output_sparse_length m r cs j E).symm k))
      (Fin.addCases (fun k : Fin m => MvPolynomial.X (Fin.castAdd r k))
        (Fin.addCases
          (fun _ : Fin 1 => Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Fin.natAdd m j)) f)
          (fun i : Fin r => Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Fin.natAdd m j)) f*
            MvPolynomial.X (Fin.natAdd m i)^E)) k) := by
  classical
  have hGet : (weightedOutputSparse m r cs j E)[Fin.cast (weighted_output_sparse_length m r cs j E).symm k]=
      Fin.addCases
        (fun k : Fin m => [{coefficient := [1],exponent := fun v => if v=Fin.castAdd r k then 1 else 0}])
        (Fin.addCases
          (fun _ : Fin 1 => powerBasisSparse cs (Fin.natAdd m j))
          (fun i : Fin r => weightedPowerBasisSparse cs
            (Fin.natAdd m j) (Fin.natAdd m i) E)) k := by
    simp only [weightedOutputSparse,Fin.getElem_fin,Fin.val_cast,List.getElem_ofFn]
  unfold sparsePolynomials
  rw [hGet]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.addCases_left,List.foldl_cons,List.foldl_nil,zero_add]
    change (MvPolynomial.C (Q.scalar [1]) : MvPolynomial (Fin (m+r)) Q.Field)*
      (∏ v : Fin (m+r),(MvPolynomial.X v : MvPolynomial (Fin (m+r)) Q.Field)^
        (if v=Fin.castAdd r k then 1 else 0))=(MvPolynomial.X (Fin.castAdd r k) : MvPolynomial (Fin (m+r)) Q.Field)
    rw [scalar_one,MvPolynomial.C_1,one_mul]
    simpa only [pow_one] using (variable_basis_power_product_over (R:=Q.Field) (Fin.castAdd r k) 1)
  · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · simp only [Fin.addCases_right,Fin.addCases_left]
      have hFold := power_basis_sparse_polynomial_over Q cs (Fin.natAdd m j)
      have hCoefficients := polynomial_coordinate_list_sum_over Q f cs hLength hCoord (Fin.natAdd m j)
      convert hFold.trans hCoefficients using 1 <;> rfl
    · simp only [Fin.addCases_right]
      have hFold := weighted_power_basis_sparse_polynomial_over Q cs
        (Fin.natAdd m j) (Fin.natAdd m i) E
      have hCoefficients := congrArg
        (fun q : MvPolynomial (Fin (m+r)) Q.Field => q*MvPolynomial.X (Fin.natAdd m i)^E)
        (polynomial_coordinate_list_sum_over Q f cs hLength hCoord (Fin.natAdd m j))
      convert hFold.trans hCoefficients using 1 <;> rfl
end APSCounting893.Main
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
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
end Component_13

section Component_14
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
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_variable_gate_fold {n : ℕ} (P : CoefficientPresentation)
    (is : List (Fin n)) (values : List (MvPolynomial (Fin n) P.Field)) :
    (is.map ArithmeticGate.variable).foldl (polynomialCircuitStep P) (some values)=
      some (values++is.map MvPolynomial.X) := by
  induction is generalizing values with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.foldl_cons]
    change (is.map ArithmeticGate.variable).foldl (polynomialCircuitStep P)
      (some (values++[MvPolynomial.X i]))=_
    rw [ih]
    simp only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
lemma circuit_input_output_run {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P C.gates=some values) :
    gateListPolynomials P (circuitWithInputOutputs C).gates=
      some (values++List.ofFn MvPolynomial.X) := by
  have hVariables : List.ofFn (ArithmeticGate.variable : Fin n → ArithmeticGate n)=
      (List.ofFn id).map ArithmeticGate.variable := by simp only [List.map_ofFn,Function.comp_def,id_eq]
  change (C.gates++List.ofFn ArithmeticGate.variable).foldl (polynomialCircuitStep P) (some [])=_
  rw [List.foldl_append]
  have hSource : C.gates.foldl (polynomialCircuitStep P) (some [])=some values := hRun
  rw [hSource]
  change (List.ofFn ArithmeticGate.variable).foldl (polynomialCircuitStep P) (some values)=_
  rw [hVariables,polynomial_variable_gate_fold]
  simp only [List.map_ofFn,Function.comp_def,id_eq]
end APSCounting893.Main
end Component_15

section Component_16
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
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma circuit_input_output_correctness_proof {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit P (circuitWithInputOutputs C) ∧
      (∀ g∈(circuitWithInputOutputs C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (circuitWithInputOutputs C).outputs.length=C.outputs.length+n,
        ∀ j : Fin (C.outputs.length+n),
          circuitPolynomials P (circuitWithInputOutputs C) (Fin.cast hCount.symm j)=
            Fin.addCases (circuitPolynomials P C) MvPolynomial.X j := by
  classical
  obtain ⟨values,hRun,hLen,hRelation⟩ := circuit_output_polynomial_values P C hValid (by
    intro g hg
    have h := hNoDiv g hg
    cases g <;> first | trivial | exact h)
    (circuitPolynomials P C) rfl (fun _ => rfl)
  let D := circuitWithInputOutputs C
  let out := values++List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field)
  have hDRun : gateListPolynomials P D.gates=some out := circuit_input_output_run P C values hRun
  have hDNoDiv : ∀ g∈D.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · have h := hNoDiv g hg
      cases g <;> first | trivial | exact h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      trivial
  have hScalar : ∀ g∈D.gates,match g with | .constant cs => P.ValidScalar cs | _ => True := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · have h := hValid.1 g hg
      cases g <;> first | trivial | exact h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      trivial
  have hOld : List.Forall₂ (fun (w : ℕ) p => out[w]?=some p)
      C.outputs (List.ofFn (circuitPolynomials P C)) := by
    apply hRelation.imp
    intro w p h
    exact prefix_get_some ⟨_,rfl⟩ h
  have hNew : List.Forall₂ (fun (w : ℕ) p => out[w]?=some p)
      (List.ofFn (fun i : Fin n => C.gates.length+i.val))
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field)) := by
    apply List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn])
    intro i hi hj
    have hiN : i<n := by simpa only [List.length_ofFn] using hi
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    change (values++List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field))[C.gates.length+i]?=some (MvPolynomial.X ⟨i,hiN⟩)
    rw [←hLen]
    simp [List.getElem?_append_right,hiN]
  let F : Fin (C.outputs.length+n) → MvPolynomial (Fin n) P.Field := Fin.addCases (circuitPolynomials P C) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field)
  have hRel : List.Forall₂ (fun (w : ℕ) p => out[w]?=some p) D.outputs (List.ofFn F) := by
    have he : List.ofFn F=List.ofFn (circuitPolynomials P C)++
        List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field) :=
      List.ofFn_fin_append _ _
    rw [he]
    exact List.rel_append hOld hNew
  have hOutputs := circuit_outputs_exist_of_forall_two_values out D.outputs (List.ofFn F) hRel
  have hDValid : ValidCircuit P D := valid_circuit_of_polynomial_run P D.gates D.outputs out
    hDRun (by
      intro g hg
      have h := hDNoDiv g hg
      cases g <;> first | trivial | exact h) hScalar hOutputs
  obtain ⟨hCount,hFamily⟩ := circuit_polynomial_family_from_run P D out (List.ofFn F) hDRun
    (by
      intro g hg
      have h := hDNoDiv g hg
      cases g <;> first | trivial | exact h) hRel
  have hCount' : D.outputs.length=C.outputs.length+n := hCount.trans (List.length_ofFn ..)
  refine ⟨hDValid,?_,hCount',?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have he := hFamily (Fin.cast (List.length_ofFn (f:=F)).symm j)
    have hIndex : Fin.cast hCount.symm (Fin.cast (List.length_ofFn (f:=F)).symm j)=
        Fin.cast hCount'.symm j := Fin.ext rfl
    rw [hIndex] at he
    have hValue : (List.ofFn F)[Fin.cast (List.length_ofFn (f:=F)).symm j]=F j := by
      simp only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast]
    rw [hValue] at he
    exact he
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_parameter_substitution_over {K : Type} [Field K] {a b : ℕ}
    (U : Fin a → MvPolynomial (Fin b) K) (g : Polynomial K) (i : Fin a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C U)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) g)=
      Polynomial.eval₂ MvPolynomial.C (U i) g := by
  have h := Polynomial.hom_eval₂ (p:=g)
    (f:=(MvPolynomial.C : K →+* MvPolynomial (Fin a) K))
    (g:=(MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial (Fin b) K) U))
    (MvPolynomial.X i)
  simpa only [MvPolynomial.eval₂Hom_comp_C,MvPolynomial.eval₂Hom_X'] using h
lemma weighted_parameter_circuit_correctness_over_proof (P : CoefficientPresentation) {r : ℕ} (C : ArithmeticCircuit r)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (f : Polynomial P.Field) (cs : List ℚ)
    (hLength : cs.length=f.natDegree+1)
    (hCoord : ∀ k : Fin cs.length,P.scalar [cs[k]]=f.coeff k.val)
    (hScalars : ∀ q∈cs,P.ValidScalar [q]) (j : Fin r) (D : ℕ) :
    let W := weightedParameterCircuit C cs j (f.natDegree*D)
    ValidCircuit P W ∧
      (∀ g∈W.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : W.outputs.length=C.outputs.length+(1+r),
        ∀ k : Fin (C.outputs.length+(1+r)),
          circuitPolynomials P W (Fin.cast hCount.symm k)=
            weightedParameterSystem (K:=P.Field) (fun i => circuitPolynomials P C i) f j D k := by
  dsimp only
  let S := weightedOutputSparse C.outputs.length r cs j (f.natDegree*D)
  let A := circuitWithInputOutputs C
  let B := sparseToArithmeticCircuit S
  obtain ⟨hA,hANoDiv,hACount,hAPolys⟩ := circuit_input_output_correctness_proof P C hValid (by
    intro g hg
    have h := hNoDiv g hg
    cases g <;> first | trivial | exact h)
  obtain ⟨hB,hBNoDiv,hBAPS,hBCount,hBPolys⟩ :=
    sparse_circuit_correctness P S
      (weighted_output_sparse_valid_over P C.outputs.length r cs j (f.natDegree*D) hScalars)
  obtain ⟨hW,hWNoDiv,hWCount,hWPolys⟩ :=
    compose_circuit_correctness P B A hB hA (by
      intro g hg
      have h := hBNoDiv g hg
      cases g <;> first | trivial | exact h) (by
      intro g hg
      have h := hANoDiv g hg
      cases g <;> first | trivial | exact h) hACount
  have hSCount : S.length=C.outputs.length+(1+r) := weighted_output_sparse_length .. 
  have hCount : (weightedParameterCircuit C cs j (f.natDegree*D)).outputs.length=
      C.outputs.length+(1+r) := hWCount.trans (hBCount.trans hSCount)
  let U : Fin (C.outputs.length+r) → MvPolynomial (Fin r) P.Field :=
    fun i => circuitPolynomials P A (Fin.cast hACount.symm i)
  let F : Fin C.outputs.length → MvPolynomial (Fin r) P.Field :=
    fun i => circuitPolynomials P C i
  have hU : U=Fin.addCases F MvPolynomial.X := by
    funext i
    exact hAPolys i
  let φ := MvPolynomial.eval₂Hom (MvPolynomial.C : P.Field →+* MvPolynomial (Fin r) P.Field) U
  have hOld (i : Fin C.outputs.length) : U (Fin.castAdd r i)=F i := (congrFun hU (Fin.castAdd r i)).trans (Fin.addCases_left i)
  have hInput (i : Fin r) : U (Fin.natAdd C.outputs.length i)=MvPolynomial.X i := (congrFun hU (Fin.natAdd C.outputs.length i)).trans (Fin.addCases_right i)
  refine ⟨hW,?_,hCount,?_⟩
  · intro g hg
    have h := hWNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro k
    let s : Fin S.length := Fin.cast hSCount.symm k
    let b : Fin B.outputs.length := Fin.cast hBCount.symm s
    have hIndex : Fin.cast hWCount.symm b=Fin.cast hCount.symm k := Fin.ext rfl
    have hWPoly := hWPolys b
    rw [hIndex] at hWPoly
    have hBPoly := hBPolys s
    have hSparse := weighted_output_sparse_polynomial_over P C.outputs.length r f cs hLength hCoord j (f.natDegree*D) k
    have hSIndex : s=Fin.cast (weighted_output_sparse_length C.outputs.length r
        cs j (f.natDegree*D)).symm k := Fin.ext rfl
    rw [hSIndex] at hBPoly
    have hBFinal := hBPoly.trans hSparse
    have hMapped := congrArg φ hBFinal
    apply hWPoly.trans (hMapped.trans ?_)
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [weightedParameterSystem,Fin.addCases_left,φ,MvPolynomial.eval₂Hom_X'] using hOld k
    · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
      · simp only [Fin.addCases_right,Fin.addCases_left,weightedParameterSystem]
        change (MvPolynomial.eval₂Hom MvPolynomial.C U)
          (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Fin.natAdd C.outputs.length j)) f)=_
        rw [polynomial_parameter_substitution_over,hInput] <;> rfl
      · simp only [Fin.addCases_right,weightedParameterSystem]
        change φ ((Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Fin.natAdd C.outputs.length j)) f)*
          MvPolynomial.X (Fin.natAdd C.outputs.length i)^(f.natDegree*D))=_
        simp only [map_mul,map_pow,φ,polynomial_parameter_substitution_over,MvPolynomial.eval₂Hom_X',hInput] <;> rfl
end APSCounting893.Main
end Component_18

open APSCounting893.Main
theorem solution (P : CoefficientPresentation) {r : ℕ} (C : ArithmeticCircuit r)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (f : Polynomial P.Field) (cs : List ℚ)
    (hLength : cs.length=f.natDegree+1)
    (hCoord : ∀ k : Fin cs.length,P.scalar [cs[k]]=f.coeff k.val)
    (hScalars : ∀ q∈cs,P.ValidScalar [q]) (j : Fin r) (D : ℕ) :
    let W := weightedParameterCircuit C cs j (f.natDegree*D)
    ValidCircuit P W ∧
      (∀ g∈W.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : W.outputs.length=C.outputs.length+(1+r),
        ∀ k : Fin (C.outputs.length+(1+r)),
          circuitPolynomials P W (Fin.cast hCount.symm k)=
            weightedParameterSystem (K:=P.Field) (fun i => circuitPolynomials P C i) f j D k := by
  exact APSCounting893.Main.weighted_parameter_circuit_correctness_over_proof P C hValid hNoDiv f cs hLength hCoord hScalars j D
