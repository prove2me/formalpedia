-- Prove2me | solution 1 for APSCounting893.Main.generator_reduced_sampling_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:51:06.477164+00:00
-- url     : https://prove2.me/submissions/c74830d0-26f7-4980-96c4-c9a569f30e81

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.List.GetD
import Theorems.hex_75.hex_a3.Thm_APSCounting893_Main_generator_sampled_resultant_trailing_test_in_ch
import Theorems.hex_66.hex_bc.Thm_APSCounting893_Main_power_basis_prefix_reduced_aps_sampling_success
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Classical in
noncomputable def sampleBasisPolynomial (K : Type) [CommRing K]
    (xs : List ℤ) (b j : ℕ) : Polynomial K :=
  Polynomial.ofFn b (fun r => (((xs[j*b+r.val]?).getD 0) : K))
lemma sample_basis_polynomial_coeff (K : Type) [CommRing K]
    (xs : List ℤ) (b j r : ℕ) :
    (sampleBasisPolynomial K xs b j).coeff r =
      if r < b then (((xs[j*b+r]?).getD 0) : K) else 0 := by
  classical
  unfold sampleBasisPolynomial
  by_cases hr : r < b
  · rw [if_pos hr,Polynomial.ofFn_coeff_eq_val_of_lt (n:=b) (i:=r) _ hr]
  · rw [if_neg hr,Polynomial.ofFn_coeff_eq_zero_of_ge (n:=b) (i:=r) _ (by omega)]
lemma sample_basis_polynomial_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (xs : List ℤ) (b j : ℕ) :
    Polynomial.map phi (sampleBasisPolynomial R xs b j) = sampleBasisPolynomial S xs b j := by
  ext r
  rw [Polynomial.coeff_map,sample_basis_polynomial_coeff,sample_basis_polynomial_coeff]
  split_ifs <;> simp

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma sample_basis_polynomial_eq_sum (K : Type) [CommRing K] (xs : List ℤ) (b j : ℕ) :
    sampleBasisPolynomial K xs b j =
      ∑ r : Fin b,Polynomial.monomial r.val (((xs[j*b+r.val]?).getD 0) : K) := by
  classical
  unfold sampleBasisPolynomial
  exact Polynomial.ofFn_eq_sum_monomial _
lemma sample_basis_polynomial_parameter_degree (K : Type) [CommRing K] [Nontrivial K]
    (xs : List ℤ) (b j n : ℕ) :
    (polynomialAtParameter n (sampleBasisPolynomial K xs b j)).totalDegree ≤ b := by
  classical
  rw [sample_basis_polynomial_eq_sum,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro r hr
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa only [MvPolynomial.totalDegree_X,Nat.mul_one] using r.isLt.le)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def powerBasisSampleCoordinates (p b : ℕ) (a : List ℕ) : List ℤ :=
  (List.range (a.length*b)).map (fun i => (((a[i/b]?).getD 0/p^(i%b)%p : ℕ) : ℤ))
lemma power_basis_sample_coordinates_length (p b : ℕ) (a : List ℕ) :
    (powerBasisSampleCoordinates p b a).length=a.length*b := by
  simp only [powerBasisSampleCoordinates,List.length_map,List.length_range]
lemma power_basis_sample_coordinates_lookup (p b : ℕ) (a : List ℕ)
    (hb : 0<b) (j r : ℕ) (hj : j<a.length) (hr : r<b) :
    ((powerBasisSampleCoordinates p b a)[j*b+r]?).getD 0=
      ((((a[j]?).getD 0)/p^r%p : ℕ) : ℤ) := by
  have hi : j*b+r<a.length*b := calc
    j*b+r<j*b+b := Nat.add_lt_add_left hr _
    _=(j+1)*b := by ring
    _≤a.length*b := Nat.mul_le_mul_right _ (by omega)
  have hDiv : (j*b+r)/b=j := by
    rw [Nat.add_comm,Nat.add_mul_div_right r j hb,Nat.div_eq_of_lt hr,zero_add]
  have hMod : (j*b+r)%b=r := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]
  simp only [powerBasisSampleCoordinates,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,hDiv,hMod]
lemma power_basis_sample_coordinates_value (p b : ℕ) (a : List ℕ)
    (hb : 0<b) (j : ℕ) (hj : j<a.length) (f : Polynomial (ZMod p)) :
    let rho : Polynomial ℤ →+* AdjoinRoot f :=
      (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
    rho (sampleBasisPolynomial ℤ (powerBasisSampleCoordinates p b a) b j)=
      ∑ r : Fin b, (((a[j]?).getD 0/p^r.val%p : ℕ) : AdjoinRoot f)*AdjoinRoot.root f^r.val := by
  classical
  dsimp only
  rw [sample_basis_polynomial_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [power_basis_sample_coordinates_lookup p b a hb j r.val hj r.isLt]
  simp only [RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_monomial,
    map_natCast,Int.cast_natCast]
  rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  simp only [map_natCast]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generator_sample_parameter_values (p b s M : ℕ) (theta : Fin s → Fin M)
    (hb : 0<b) (f : Polynomial (ZMod p)) (j : Fin s) :
    let a := List.ofFn (fun i => (theta i).val)
    let xs := powerBasisSampleCoordinates p b a
    let rho : Polynomial ℤ →+* AdjoinRoot f :=
      (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
    rho (sampleBasisPolynomial ℤ xs b j.val)=
      ∑ r : Fin b, (((theta j).val/p^r.val%p : ℕ) : AdjoinRoot f)*AdjoinRoot.root f^r.val := by
  dsimp only
  have h := power_basis_sample_coordinates_value p b (List.ofFn (fun i : Fin s => (theta i).val)) hb j.val
    (by simpa only [List.length_ofFn] using j.isLt) f
  have hA : ((List.ofFn (fun i : Fin s => (theta i).val))[j.val]?).getD 0=(theta j).val := by
    simp only [List.getElem?_ofFn]
    rw [dif_pos j.isLt]
    rfl
  simpa only [hA] using h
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

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generator_integer_lift_degree {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) (F : MvPolynomial (Fin n) ℤ)
    (hF : MvPolynomial.map (Int.castRingHom ℚ) F=circuitPolynomials .rational C j) :
    F.totalDegree≤2^(C.gates.length+1) := by
  have hBound := (divisionFree_circuitPolynomials_totalDegree_le .rational C hValid hNoDiv j).trans
    (outputFormalDegree_le_exponential C j)
  change (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).totalDegree≤2^C.gates.length at hBound
  have hBound' : F.totalDegree≤2^C.gates.length := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    have hNe : (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).coeff e≠0 := by
      have hEq := congrArg (fun q : MvPolynomial (Fin n) ℚ => q.coeff e) hF
      have hMapNe : (MvPolynomial.map (Int.castRingHom ℚ) F).coeff e≠0 := by
        rw [MvPolynomial.coeff_map]
        exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr
          (MvPolynomial.mem_support_iff.mp he)
      intro hz
      exact hMapNe (hEq.trans hz)
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)).trans hBound
  exact hBound'.trans (Nat.pow_le_pow_right (by omega) (by omega))
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry
open MvPolynomial
lemma coefficient_map_totalDegree_le {R S sigma : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial sigma R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

lemma affineLineEquations_degree_bound
    {K : Type} [Field K] (F : ReducedMap K) (c alpha : Affine K F.n)
    (i : Fin ((F.n+1)+F.n)) :
    (affineLineEquations F.toRawMap c alpha i).totalDegree ≤ F.d := by
  classical
  have hd : 1 ≤ F.d := by have := F.degree_ge_two; omega
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [affineLineEquations, Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hd
    · apply (totalDegree_rename_le _ _).trans
      apply (coefficient_map_totalDegree_le
        (Polynomial.C : K →+* Polynomial K) (F.F j)).trans
      exact F.degree_bound j
  · simp only [affineLineEquations, Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hd
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C, totalDegree_X, zero_add] using hd
    · simpa only [totalDegree_C] using Nat.zero_le F.d
end APSCounting893.Main.FieldGeometry
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generator_reduced_sampling_probability_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)]
        (n : ℕ) (C : ArithmeticCircuit n) (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          let G := fun j => MvPolynomial.map (Int.castRingHom (AdjoinRoot f)) (F j)
          let delta := 2^(C.gates.length+1)
          ∀ M : ℕ,0<n → f.Monic → 0<M → M≤p^f.natDegree →
            48*((n+(n+1))+1)*(2*(n+(n+1))+1)*delta^(n+(n+1))≤M →
            RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map
              (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j)))=
              ((n : ℕ∞) : WithBot ℕ∞) →
            let samples := fun theta : Fin (n+n+(n+1)) → Fin M =>
              powerBasisSampleCoordinates p f.natDegree (List.ofFn (fun i => (theta i).val))
            (Set.ncard {theta : Fin (n+n+(n+1)) → Fin M |
              L (pairWord (Turing.MultiTapeTM.frame (C.encode++encodeList encodeInt (samples theta))++f.natDegree.bits)
                (encodeNat p++encodeList encodeNat
                  ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1))∈imageClosure
                (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j))} : ℝ) /
              (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ)≥(11:ℝ)/12 := by
  classical
  obtain ⟨L,hL,hTest⟩ := generator_sampled_resultant_trailing_test_in_ch
  refine ⟨L,hL,?_⟩
  intro p hp f hIrred n C hOutput hValid hNoDiv F hFQ
  try dsimp only
  intro M hn hf hM hCard hSize hDim
  try dsimp only
  let delta := 2^(C.gates.length+1)
  let G := fun j => MvPolynomial.map (Int.castRingHom (AdjoinRoot f)) (F j)
  have hDelta : 2≤delta := by dsimp [delta];exact Nat.le_self_pow (by omega) 2
  have hGD (j : Fin (n+1)) : (G j).totalDegree≤delta :=
    (FieldGeometry.coefficient_map_totalDegree_le _ _).trans
      (generator_integer_lift_degree C hValid hNoDiv (Fin.cast hOutput.symm j) (F j) (hFQ j))
  have hb : 0<f.natDegree := (Fact.out : Irreducible f).natDegree_pos
  let beta := fun a : Fin M => ∑ r : Fin f.natDegree,
    ((a.val/p^r.val%p : ℕ) : AdjoinRoot f)*AdjoinRoot.root f^r.val
  have hProb := power_basis_prefix_reduced_aps_sampling_success p f G delta hn hDelta hGD hDim hf hCard hM hSize
  have hSame (theta : Fin (n+n+(n+1)) → Fin M) :
      L (pairWord (Turing.MultiTapeTM.frame (C.encode++encodeList encodeInt
          (powerBasisSampleCoordinates p f.natDegree (List.ofFn (fun i => (theta i).val))))++f.natDegree.bits)
        (encodeNat p++encodeList encodeNat ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
        MvPolynomial.eval (fun _ : Fin 4 => (0:AdjoinRoot f))
          (nestedTrailing [0,1,2] (auxiliaryResultant G
            (fun i => beta (theta ((i.castAdd n).castAdd (n+1))))
            (fun i => beta (theta ((i.natAdd n).castAdd (n+1))))
            (fun i => beta (theta (i.natAdd (n+n)))) (fun _ => delta)))=0 := by
    let xs := powerBasisSampleCoordinates p f.natDegree (List.ofFn (fun i => (theta i).val))
    let rho : Polynomial ℤ →+* AdjoinRoot f :=
      (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
    have hRho : rho.comp Polynomial.C=Int.castRingHom (AdjoinRoot f) := by
      ext z
      change rho (Polynomial.C z)=(z:AdjoinRoot f)
      rw [show (Polynomial.C z : Polynomial ℤ)=(z:Polynomial ℤ) from
        map_intCast (Polynomial.C : ℤ →+* Polynomial ℤ) z]
      exact map_intCast rho z
    have hParams (j : Fin (n+n+(n+1))) :
        rho (sampleBasisPolynomial ℤ xs f.natDegree j.val)=beta (theta j) :=
      generator_sample_parameter_values p f.natDegree (n+n+(n+1)) M theta hb f j
    have h := hTest n C xs f.natDegree hOutput hValid hNoDiv F hFQ p (Fact.out : p.Prime) f hf hb
    change _ ↔ MvPolynomial.eval (fun _ : Fin 4 => (0:AdjoinRoot f))
      (nestedTrailing [0,1,2] (auxiliaryResultant
        (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
        (fun j : Fin n => rho (sampleBasisPolynomial ℤ xs f.natDegree j.val))
        (fun j : Fin n => rho (sampleBasisPolynomial ℤ xs f.natDegree (n+j.val)))
        (fun j : Fin (n+1) => rho (sampleBasisPolynomial ℤ xs f.natDegree (n+n+j.val))) (fun _ => delta)))=0 at h
    rw [hRho] at h
    have hc (i : Fin n) : rho (sampleBasisPolynomial ℤ xs f.natDegree i.val)=
        beta (theta ((i.castAdd n).castAdd (n+1))) := by
      simpa only [Fin.coe_castAdd] using hParams ((i.castAdd n).castAdd (n+1))
    have ha (i : Fin n) : rho (sampleBasisPolynomial ℤ xs f.natDegree (n+i.val))=
        beta (theta ((i.natAdd n).castAdd (n+1))) := by
      simpa only [Fin.coe_castAdd,Fin.coe_natAdd] using hParams ((i.natAdd n).castAdd (n+1))
    have hl (i : Fin (n+1)) : rho (sampleBasisPolynomial ℤ xs f.natDegree (n+n+i.val))=
        beta (theta (i.natAdd (n+n))) := by
      simpa only [Fin.coe_natAdd] using hParams (i.natAdd (n+n))
    simpa only [hc,ha,hl] using h
  have hSets : {theta : Fin (n+n+(n+1)) → Fin M |
      L (pairWord (Turing.MultiTapeTM.frame (C.encode++encodeList encodeInt
          (powerBasisSampleCoordinates p f.natDegree (List.ofFn (fun i => (theta i).val))))++f.natDegree.bits)
        (encodeNat p++encodeList encodeNat ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
        (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1))∈imageClosure
          (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j))} =
      {theta : Fin (n+n+(n+1)) → Fin M |
        MvPolynomial.eval (fun _ : Fin 4 => (0:AdjoinRoot f))
          (nestedTrailing [0,1,2] (auxiliaryResultant G
            (fun i => beta (theta ((i.castAdd n).castAdd (n+1))))
            (fun i => beta (theta ((i.natAdd n).castAdd (n+1))))
            (fun i => beta (theta (i.natAdd (n+n)))) (fun _ => delta)))=0 ↔
          (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1))∈imageClosure
            (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j))} := by
    ext theta
    simp only [Set.mem_setOf_eq,hSame]
  rw [hSets]
  exact hProb
end APSCounting893.Main
end Component_16

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)]
        (n : ℕ) (C : ArithmeticCircuit n) (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          let G := fun j => MvPolynomial.map (Int.castRingHom (AdjoinRoot f)) (F j)
          let delta := 2^(C.gates.length+1)
          ∀ M : ℕ,0<n → f.Monic → 0<M → M≤p^f.natDegree →
            48*((n+(n+1))+1)*(2*(n+(n+1))+1)*delta^(n+(n+1))≤M →
            RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map
              (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j)))=
              ((n : ℕ∞) : WithBot ℕ∞) →
            let samples := fun theta : Fin (n+n+(n+1)) → Fin M =>
              (List.range ((List.ofFn (fun i : Fin (n+n+(n+1)) => (theta i).val)).length*f.natDegree)).map (fun j => Int.ofNat (((List.ofFn (fun i : Fin (n+n+(n+1)) => (theta i).val))[j/f.natDegree]?).getD 0 / p^(j%f.natDegree)%p))
            (Set.ncard {theta : Fin (n+n+(n+1)) → Fin M |
              L (pairWord (Turing.MultiTapeTM.frame (C.encode++encodeList encodeInt (samples theta))++f.natDegree.bits)
                (encodeNat p++encodeList encodeNat
                  ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
              (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1))∈imageClosure
                (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (G j))} : ℝ) /
              (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ)≥(11:ℝ)/12 := by
  exact generator_reduced_sampling_probability_proof

