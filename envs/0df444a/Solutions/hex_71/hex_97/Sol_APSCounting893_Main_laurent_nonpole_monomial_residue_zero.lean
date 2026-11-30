-- Prove2me | solution 1 for APSCounting893.Main.laurent_nonpole_monomial_residue_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:34.686197+00:00
-- url     : https://prove2.me/submissions/3b9c762b-fe98-4ec3-b1ba-0daec0be868e

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic
import Theorems.hex_1e.hex_dc.Thm_APSCounting893_Main_laurent_jacobian_residue_identities
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma derivation_unit_log_mul {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u v : Aˣ) :
    (↑(u*v)⁻¹ : A)*D ↑(u*v)=(↑u⁻¹ : A)*D ↑u+(↑v⁻¹ : A)*D ↑v := by
  rw [mul_inv_rev,Units.val_mul,Units.val_mul,Derivation.leibniz]
  simp only [smul_eq_mul,mul_add]
  calc
    _ = ((↑u⁻¹ : A)*↑u)*((↑v⁻¹ : A)*D ↑v)+((↑v⁻¹ : A)*↑v)*((↑u⁻¹ : A)*D ↑u) := by ring
    _ = _ := by rw [Units.inv_mul,Units.inv_mul,one_mul,one_mul,add_comm]
noncomputable def derivationUnitLogarithm {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : Additive Aˣ →+ A where
  toFun u:=(↑u.toMul⁻¹ : A)*D ↑u.toMul
  map_zero':=by simp
  map_add':=by
    intro u v
    exact derivation_unit_log_mul D u.toMul v.toMul
lemma derivation_unit_log_zpow {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u : Aˣ) (m : ℤ) :
    (↑(u^m)⁻¹ : A)*D ↑(u^m)=m • ((↑u⁻¹ : A)*D ↑u) := by
  exact (derivationUnitLogarithm D).map_zsmul m (Additive.ofMul u)
lemma derivation_unit_zpow {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u : Aˣ) (m : ℤ) :
    D ↑(u^m)=(m : A)*↑(u^m)*(↑u⁻¹ : A)*D ↑u := by
  have hh:=congrArg (fun a : A=>(↑(u^m) : A)*a) (derivation_unit_log_zpow D u m)
  rw [Units.mul_inv_cancel_left] at hh
  simpa only [zsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hh
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma rational_inverse_integer_mul {R : Type} [CommRing R] [Algebra ℚ R] (m : ℤ) (hm : m≠0) :
    algebraMap ℚ R ((m : ℚ)⁻¹)*(m : R)=1 := by
  have hq : (m : ℚ)≠0:=by exact_mod_cast hm
  rw [←map_intCast (algebraMap ℚ R),←map_mul,inv_mul_cancel₀ hq,map_one]
lemma derivation_unit_primitive {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (D : Derivation R A A) (u : Aˣ) (m : ℤ) (hm : m≠-1) :
    D (algebraMap ℚ R (((m+1 : ℤ) : ℚ)⁻¹) • (↑(u^(m+1)) : A))=
      (↑(u^m) : A)*D ↑u := by
  have hm1 : m+1≠0:=by omega
  let c : R:=algebraMap ℚ R (((m+1 : ℤ) : ℚ)⁻¹)
  have hc : algebraMap R A c*((m+1 : ℤ) : A)=1 := by
    simpa only [map_mul,map_intCast,map_one] using
      congrArg (algebraMap R A) (rational_inverse_integer_mul (R:=R) (m+1) hm1)
  have hu : (↑(u^(m+1)) : A)*(↑u⁻¹ : A)=↑(u^m) := by
    rw [zpow_add,zpow_one,Units.val_mul,mul_assoc,Units.mul_inv,mul_one]
  rw [Derivation.map_smul,derivation_unit_zpow,Algebra.smul_def]
  change algebraMap R A c*_=_
  calc
    _ = (algebraMap R A c*((m+1 : ℤ) : A))*
        ((↑(u^(m+1)) : A)*(↑u⁻¹ : A))*D ↑u := by ring
    _ = _ := by rw [hc,hu,one_mul]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentEulerLinear_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=AddMonoidAlgebra.single e ((e i : R)*a) := by
  change (Finsupp.lsum R (fun e : Fin n →₀ ℤ=>(e i : R) •
    (AddMonoidAlgebra.lsingle e : R →ₗ[R] MultivariateLaurent n R))) (Finsupp.single e a)=_
  rw [Finsupp.lsum_single]
  simp only [LinearMap.smul_apply,AddMonoidAlgebra.lsingle_apply,AddMonoidAlgebra.smul_single,smul_eq_mul]
lemma laurentEulerLinear_leibniz {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentEulerLinear i (p*q)=p*laurentEulerLinear i q+q*laurentEulerLinear i p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [add_mul,map_add,hp,hq,mul_add];ring
  | single e a=>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add p q hp hq=>simp only [mul_add,map_add,hp,hq,add_mul];ring
    | single f b=>
      simp only [AddMonoidAlgebra.single_mul_single,laurentEulerLinear_single,Finsupp.add_apply,
        Int.cast_add]
      rw [add_comm f e,←AddMonoidAlgebra.single_add]
      congr 1
      ring
noncomputable def laurentEuler {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R) where
  toLinearMap:=laurentEulerLinear i
  map_one_eq_zero':=by
    change laurentEulerLinear i (AddMonoidAlgebra.single 0 1)=0
    simp [laurentEulerLinear_single]
  leibniz':=by
    intro p q
    simpa only [smul_eq_mul] using laurentEulerLinear_leibniz i p q
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentPartial {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R):=
  AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R) • laurentEuler i
lemma laurentPartial_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentPartial i (AddMonoidAlgebra.single e a)=
      AddMonoidAlgebra.single (e-Finsupp.single i (1 : ℤ)) ((e i : R)*a) := by
  rw [laurentPartial,Derivation.smul_apply]
  change AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R)*
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=_
  rw [laurentEulerLinear_single,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  abel
lemma laurentResidueExponent_apply {n : ℕ} (i : Fin n) : laurentResidueExponent n i=-1:=rfl
lemma laurentResidue_single {R : Type} [CommRing R] {n : ℕ} (e : Fin n →₀ ℤ) (a : R) :
    laurentResidue (AddMonoidAlgebra.single e a)=if e=laurentResidueExponent n then a else 0 := by
  classical
  change Finsupp.single e a (laurentResidueExponent n)=_
  simp only [Finsupp.single_apply]
lemma laurentResidue_partial_eq_zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (p : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p)=0 := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [map_add,hp,hq,zero_add]
  | single e a=>
    rw [laurentPartial_single,laurentResidue_single]
    by_cases h : e-Finsupp.single i (1 : ℤ)=laurentResidueExponent n
    · have hi:=congrArg (fun b : Fin n →₀ ℤ=>b i) h
      simp only [Finsupp.sub_apply,Finsupp.single_eq_same,laurentResidueExponent_apply] at hi
      have he : e i=0:=by omega
      simp [h,he]
    · simp [h]
lemma laurentResidue_integration_by_parts {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p*q)=-laurentResidue (p*laurentPartial i q) := by
  have hh:=laurentResidue_partial_eq_zero i (p*q)
  rw [Derivation.leibniz,map_add] at hh
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [smul_eq_mul,mul_comm,add_comm] using hh
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobianMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianMultilinear F=laurentJacobian F:=rfl
lemma laurentJacobianResidueMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianResidueMultilinear F=laurentResidue (laurentJacobian F):=rfl
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurentJacobian_update_row {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i : Fin n) (p : MultivariateLaurent n R) :
    laurentJacobian (Function.update F i p)=
      ((Matrix.of (fun a b=>laurentPartial b (F a))).updateRow i (laurentGradient p)).det := by
  classical
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  by_cases h : a=i
  · subst a
    simp [Matrix.updateRow,laurentJacobian,laurentGradient,LinearMap.pi_apply]
  · simp [Matrix.updateRow,laurentJacobian,laurentGradient,LinearMap.pi_apply,h]
    rfl
lemma laurentJacobian_update_add {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i : Fin n) (p q : MultivariateLaurent n R) :
    laurentJacobian (Function.update F i (p+q))=
      laurentJacobian (Function.update F i p)+laurentJacobian (Function.update F i q) := by
  exact laurentJacobianMultilinear.map_update_add F i p q
lemma laurentJacobian_update_mul {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i : Fin n) (p q : MultivariateLaurent n R) :
    laurentJacobian (Function.update F i (p*q))=
      p*laurentJacobian (Function.update F i q)+q*laurentJacobian (Function.update F i p) := by
  classical
  have hGradient : laurentGradient (p*q)=p • laurentGradient q+q • laurentGradient p := by
    funext j
    exact (laurentPartial j).leibniz p q
  rw [laurentJacobian_update_row,hGradient,Matrix.det_updateRow_add,
    Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,
    ←laurentJacobian_update_row,←laurentJacobian_update_row]
lemma laurentJacobian_update_dependent {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i k : Fin n) (hik : i≠k)
    (p c : MultivariateLaurent n R) (hGradient : ∀ j,laurentPartial j p=c*laurentPartial j (F k)) :
    laurentJacobian (Function.update F i p)=0 := by
  classical
  rw [laurentJacobian_update_row]
  have hg : laurentGradient p=c • (Matrix.of (fun a b=>laurentPartial b (F a))) k := by
    funext j
    exact hGradient j
  rw [hg,Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero (Ne.symm hik),mul_zero]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma derivation_finite_product {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]
    (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s,f i)=∑ i ∈ s,D (f i)*∏ j ∈ s.erase i,f j := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha,Derivation.leibniz,ih,Finset.sum_insert ha,Finset.erase_insert ha]
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact mul_comm _ _
    · apply Finset.sum_congr rfl
      intro i hi
      have hai : a≠i:=fun h=>ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hai]
      rw [Finset.prod_insert (fun hh=>ha (Finset.mem_of_mem_erase hh))]
      ring
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobian_absorb_dependent {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i k : Fin n) (hik : i≠k)
    (p c g : MultivariateLaurent n R) (hGradient : ∀ j,laurentPartial j p=c*laurentPartial j (F k)) :
    laurentJacobian (Function.update F i (p*g))=
      p*laurentJacobian (Function.update F i g) := by
  rw [laurentJacobian_update_mul,laurentJacobian_update_dependent F i k hik p c hGradient,mul_zero,add_zero]
lemma laurentJacobian_absorb_product {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i : Fin n) (s : Finset (Fin n))
    (p c : Fin n → MultivariateLaurent n R) (g : MultivariateLaurent n R)
    (hAway : ∀ k ∈ s,i≠k)
    (hGradient : ∀ k ∈ s,∀ j,laurentPartial j (p k)=c k*laurentPartial j (F k)) :
    laurentJacobian (Function.update F i ((∏ k ∈ s,p k)*g))=
      (∏ k ∈ s,p k)*laurentJacobian (Function.update F i g) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert k s hk ih=>
    rw [Finset.prod_insert hk,mul_assoc]
    rw [laurentJacobian_absorb_dependent F i k (hAway k (Finset.mem_insert_self k s))
      (p k) (c k) _ (hGradient k (Finset.mem_insert_self k s))]
    rw [ih (fun a ha=>hAway a (Finset.mem_insert_of_mem ha))
      (fun a ha=>hGradient a (Finset.mem_insert_of_mem ha)),←mul_assoc]
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobian_update_scaled_gradient {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i : Fin n) (p c : MultivariateLaurent n R)
    (hGradient : ∀ j,laurentPartial j p=c*laurentPartial j (F i)) :
    laurentJacobian (Function.update F i p)=c*laurentJacobian F := by
  classical
  rw [laurentJacobian_update_row]
  have hg : laurentGradient p=c • (Matrix.of (fun a b=>laurentPartial b (F a))) i := by
    funext j
    exact hGradient j
  rw [hg,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]
  rfl
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_nonpole_monomial_residue_zero_proof {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ) (m : Fin n → ℤ)
    (hNonpole : ∃ i,m i≠-1) :
    laurentResidue ((∏ i : Fin n,(↑(u i^(m i)) : MultivariateLaurent n R))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=0 := by
  classical
  obtain ⟨i,hi⟩:=hNonpole
  let A:=MultivariateLaurent n R
  let F : Fin n → A:=fun k=>u k
  let p : Fin n → A:=fun k=>↑(u k^(m k))
  let c : Fin n → A:=fun k=>(m k : A)*↑(u k^(m k))*(↑(u k)⁻¹ : A)
  let g : A:=algebraMap ℚ R (((m i+1 : ℤ) : ℚ)⁻¹) • (↑(u i^(m i+1)) : A)
  have hRow : laurentJacobian (Function.update F i g)=p i*laurentJacobian F := by
    apply laurentJacobian_update_scaled_gradient
    intro j
    exact derivation_unit_primitive (laurentPartial j) (u i) (m i) hi
  have hAbsorb:=laurentJacobian_absorb_product F i (Finset.univ.erase i) p c g
    (fun k hk=>Ne.symm (Finset.mem_erase.mp hk).1)
    (fun k hk j=>derivation_unit_zpow (laurentPartial j) (u k) (m k))
  have hProduct : (∏ k : Fin n,p k)*laurentJacobian F=
      laurentJacobian (Function.update F i ((∏ k ∈ Finset.univ.erase i,p k)*g)) := by
    rw [hAbsorb,hRow,←Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)]
    ring
  change laurentResidue ((∏ k : Fin n,p k)*laurentJacobian F)=0
  rw [hProduct]
  have hn:=i.isLt
  exact laurent_jacobian_residue_identities.2 (by omega : 0 < n) _
end APSCounting893.Main
end Component_9

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ) (m : Fin n → ℤ)
    (hNonpole : ∃ i,m i≠-1) :
    laurentResidue ((∏ i : Fin n,(↑(u i^(m i)) : MultivariateLaurent n R))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=0 := by
  exact laurent_nonpole_monomial_residue_zero_proof u m hNonpole
