-- Prove2me | solution 1 for APSCounting893.Main.finite_laurent_residue_change
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:43.62274+00:00
-- url     : https://prove2.me/submissions/bbc0137f-c377-4800-ad11-62843c78221f

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic
import Theorems.hex_1e.hex_dc.Thm_APSCounting893_Main_laurent_jacobian_residue_identities
import Theorems.hex_71.hex_97.Thm_APSCounting893_Main_laurent_nonpole_monomial_residue_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobianMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianMultilinear F=laurentJacobian F:=rfl
lemma laurentJacobianResidueMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianResidueMultilinear F=laurentResidue (laurentJacobian F):=rfl
end APSCounting893.Main
end Component_2

section Component_3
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
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobian_update_combination {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) (i : Fin n)
    (p q r a b : MultivariateLaurent n R)
    (hGradient : ∀ j,laurentPartial j p=a*laurentPartial j q+b*laurentPartial j r) :
    laurentJacobian (Function.update F i p)=
      a*laurentJacobian (Function.update F i q)+b*laurentJacobian (Function.update F i r) := by
  classical
  rw [laurentJacobian_update_row]
  have hg : laurentGradient p=a • laurentGradient q+b • laurentGradient r := by
    funext j
    exact hGradient j
  rw [hg,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,
    ←laurentJacobian_update_row,←laurentJacobian_update_row]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_inverse_product_update {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (i : Fin n) (v : (MultivariateLaurent n R)ˣ) :
    (∏ k : Fin n,(↑((Function.update u i v) k)⁻¹ : MultivariateLaurent n R))=
      (↑v⁻¹ : MultivariateLaurent n R)*
        ∏ k ∈ Finset.univ.erase i,(↑(u k)⁻¹ : MultivariateLaurent n R) := by
  classical
  have he : (fun k : Fin n=>(↑((Function.update u i v) k)⁻¹ : MultivariateLaurent n R))=
      Function.update (fun k=>(↑(u k)⁻¹ : MultivariateLaurent n R)) i ↑v⁻¹ := by
    funext k
    by_cases h : k=i <;> simp [h]
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurent_log_jacobian_row_replace {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (i : Fin n) (v : (MultivariateLaurent n R)ˣ)
    (L : MultivariateLaurent n R)
    (hGradient : ∀ j,laurentPartial j (u i : MultivariateLaurent n R)=
      (u i : MultivariateLaurent n R)*(↑v⁻¹ : MultivariateLaurent n R)*laurentPartial j (v : MultivariateLaurent n R)+
        (u i : MultivariateLaurent n R)*laurentPartial j L) :
    laurentResidue ((∏ k : Fin n,(↑(u k)⁻¹ : MultivariateLaurent n R))*
      laurentJacobian (fun k=>(u k : MultivariateLaurent n R)))=
    laurentResidue ((∏ k : Fin n,(↑((Function.update u i v) k)⁻¹ : MultivariateLaurent n R))*
      laurentJacobian (fun k=>((Function.update u i v) k : MultivariateLaurent n R))) := by
  classical
  let A:=MultivariateLaurent n R
  let F : Fin n → A:=fun k=>u k
  let p : Fin n → A:=fun k=>↑(u k)⁻¹
  let c : Fin n → A:=fun k=>-(↑(u k)⁻¹ : A)^2
  let B : A:=∏ k ∈ Finset.univ.erase i,p k
  let S : A:=∏ k : Fin n,p k
  have hS : S=p i*B:=(Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)).symm
  have hRow : laurentJacobian F=
      (u i : A)*(↑v⁻¹ : A)*laurentJacobian (Function.update F i (v : A))+
        (u i : A)*laurentJacobian (Function.update F i L) := by
    have hh:=laurentJacobian_update_combination F i (u i : A) (v : A) L
      ((u i : A)*(↑v⁻¹ : A)) (u i : A) hGradient
    change laurentJacobian (Function.update F i (F i))=_ at hh
    simpa only [Function.update_eq_self] using hh
  have hAbsorb:=laurentJacobian_absorb_product F i (Finset.univ.erase i) p c L
    (fun k hk=>Ne.symm (Finset.mem_erase.mp hk).1) (by
      intro k hk j
      simpa only [p,c,F,smul_eq_mul] using
        (laurentPartial j).leibniz_of_mul_eq_one (Units.inv_mul (u k)))
  have hError : laurentResidue (B*laurentJacobian (Function.update F i L))=0 := by
    rw [show B*laurentJacobian (Function.update F i L)=
      laurentJacobian (Function.update F i (B*L)) from hAbsorb.symm]
    have hn:=i.isLt
    exact laurent_jacobian_residue_identities.2 (by omega : 0 < n) _
  have hF : (fun k=>((Function.update u i v) k : A))=Function.update F i (v : A) := by
    funext k
    by_cases h : k=i <;> simp [h,F]
  rw [laurent_inverse_product_update,hF]
  change laurentResidue (S*laurentJacobian F)=
    laurentResidue (((↑v⁻¹ : A)*B)*laurentJacobian (Function.update F i (v : A)))
  rw [hRow,mul_add,map_add]
  have hOne : S*((u i : A)*(↑v⁻¹ : A)*laurentJacobian (Function.update F i (v : A)))=
      ((↑v⁻¹ : A)*B)*laurentJacobian (Function.update F i (v : A)) := by
    rw [hS]
    change ((↑(u i)⁻¹ : A)*B)*_=_
    calc
      _ = ((↑(u i)⁻¹ : A)*(u i : A))*((↑v⁻¹ : A)*B)*
          laurentJacobian (Function.update F i (v : A)) := by ring
      _ = _ := by rw [Units.inv_mul,one_mul]
  have hTwo : S*((u i : A)*laurentJacobian (Function.update F i L))=
      B*laurentJacobian (Function.update F i L) := by
    rw [hS]
    change ((↑(u i)⁻¹ : A)*B)*_=_
    calc
      _ = ((↑(u i)⁻¹ : A)*(u i : A))*B*laurentJacobian (Function.update F i L) := by ring
      _ = _ := by rw [Units.inv_mul,one_mul]
  rw [hOne,hTwo,hError,add_zero]
end APSCounting893.Main
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def finiteNilpotentLog {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (N : ℕ) (h : A) : A:=
  ∑ k ∈ Finset.range N,algebraMap ℚ R ((-1 : ℚ)^k/(k+1 : ℚ)) • h^(k+1)
lemma finiteNilpotentLog_coefficient {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (k : ℕ) :
    algebraMap R A (algebraMap ℚ R ((-1 : ℚ)^k/(k+1 : ℚ)))*(k+1 : A)=(-1 : A)^k := by
  have hq : (k+1 : ℚ)≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  have hh : ((-1 : ℚ)^k/(k+1 : ℚ))*(k+1 : ℚ)=(-1 : ℚ)^k:=div_mul_cancel₀ _ hq
  have hf:=congrArg ((algebraMap R A).comp (algebraMap ℚ R)) hh
  simpa only [map_mul,RingHom.comp_apply,map_add,map_natCast,map_one,map_pow,map_neg] using hf
lemma finiteNilpotentLog_derivation {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (D : Derivation R A A) (N : ℕ) (h : A) :
    D (finiteNilpotentLog (R:=R) N h)=(∑ k ∈ Finset.range N,(-h)^k)*D h := by
  classical
  rw [finiteNilpotentLog,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Derivation.map_smul,Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,Algebra.smul_def,map_natCast,Nat.cast_add,Nat.cast_one]
  calc
    _ = (algebraMap R A (algebraMap ℚ R ((-1 : ℚ)^k/(k+1 : ℚ)))*(k+1 : A))*h^k*D h := by
      simp only [eq_natCast,Nat.cast_add,Nat.cast_one]
      ring
    _ = (-1 : A)^k*h^k*D h := by rw [finiteNilpotentLog_coefficient]
    _ = _ := by rw [←mul_pow,neg_one_mul]
lemma nilpotent_geometric_inverse {A : Type} [CommRing A] (u : Aˣ) (N : ℕ)
    (hNil : ((u : A)-1)^N=0) :
    (∑ k ∈ Finset.range N,(-((u : A)-1))^k)=(↑u⁻¹ : A) := by
  have hNeg : (-((u : A)-1))^N=0:=by rw [neg_pow,hNil,mul_zero]
  have hG:=geom_sum_mul_neg (-((u : A)-1)) N
  have hU : 1-(-((u : A)-1))=(u : A):=by ring
  rw [hU,hNeg,sub_zero] at hG
  calc
    _ = (∑ k ∈ Finset.range N,(-((u : A)-1))^k)*((u : A)*(↑u⁻¹ : A)) := by rw [Units.mul_inv,mul_one]
    _ = _ := by rw [←mul_assoc,hG,one_mul]
lemma finiteNilpotentLog_unit_derivation {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (D : Derivation R A A) (u : Aˣ) (N : ℕ)
    (hNil : ((u : A)-1)^N=0) :
    D (finiteNilpotentLog (R:=R) N ((u : A)-1))=(↑u⁻¹ : A)*D ↑u := by
  rw [finiteNilpotentLog_derivation,nilpotent_geometric_inverse u N hNil]
  simp only [map_sub,Derivation.map_one_eq_zero,sub_zero]
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma derivation_unit_log_ratio {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u v : Aˣ) :
    (↑(u*v⁻¹)⁻¹ : A)*D ↑(u*v⁻¹)=
      (↑u⁻¹ : A)*D ↑u-(↑v⁻¹ : A)*D ↑v := by
  rw [derivation_unit_log_mul]
  have hv:=derivation_unit_log_zpow D v (-1)
  simp only [zpow_neg_one,neg_one_zsmul] at hv
  rw [hv]
  rw [sub_eq_add_neg]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_nilpotent_log_jacobian_row_replace {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (i : Fin n) (v : (MultivariateLaurent n R)ˣ)
    (hNil : IsNilpotent (((u i*v⁻¹ : (MultivariateLaurent n R)ˣ) : MultivariateLaurent n R)-1)) :
    laurentResidue ((∏ k : Fin n,(↑(u k)⁻¹ : MultivariateLaurent n R))*
      laurentJacobian (fun k=>(u k : MultivariateLaurent n R)))=
    laurentResidue ((∏ k : Fin n,(↑((Function.update u i v) k)⁻¹ : MultivariateLaurent n R))*
      laurentJacobian (fun k=>((Function.update u i v) k : MultivariateLaurent n R))) := by
  classical
  obtain ⟨N,hN⟩:=hNil
  let B:=u i*v⁻¹
  let L:=finiteNilpotentLog (R:=R) N ((B : MultivariateLaurent n R)-1)
  apply laurent_log_jacobian_row_replace u i v L
  intro j
  have hLog : laurentPartial j L=(↑(u i)⁻¹ : MultivariateLaurent n R)*
      laurentPartial j (u i : MultivariateLaurent n R)-
        (↑v⁻¹ : MultivariateLaurent n R)*laurentPartial j (v : MultivariateLaurent n R) := by
    rw [show L=finiteNilpotentLog (R:=R) N ((B : MultivariateLaurent n R)-1) from rfl,
      finiteNilpotentLog_unit_derivation (laurentPartial j) B N hN]
    exact derivation_unit_log_ratio (laurentPartial j) (u i) v
  rw [hLog]
  symm
  calc
    _ = ((u i : MultivariateLaurent n R)*(↑(u i)⁻¹ : MultivariateLaurent n R))*
        laurentPartial j (u i : MultivariateLaurent n R) := by ring
    _ = _ := by rw [Units.mul_inv,one_mul]
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentUnitResidue {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) : R:=
  laurentResidue ((∏ k : Fin n,(↑(u k)⁻¹ : MultivariateLaurent n R))*
    laurentJacobian (fun k=>(u k : MultivariateLaurent n R)))
lemma laurent_unit_residue_nilpotent_invariant {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (u v : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent (((u i*(v i)⁻¹ : (MultivariateLaurent n R)ˣ) : MultivariateLaurent n R)-1)) :
    laurentUnitResidue u=laurentUnitResidue v := by
  classical
  let mix (s : Finset (Fin n)) (k : Fin n):=if k ∈ s then v k else u k
  have hMix : ∀ s : Finset (Fin n),laurentUnitResidue (mix s)=laurentUnitResidue u := by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      have he : mix ∅=u:=by funext k;simp [mix]
      rw [he]
    | @insert i s hi ih=>
      have hN : IsNilpotent ((((mix s i)*(v i)⁻¹ : (MultivariateLaurent n R)ˣ) : MultivariateLaurent n R)-1) := by
        simpa only [mix,if_neg hi] using hNil i
      have hh:=laurent_nilpotent_log_jacobian_row_replace (mix s) i (v i) hN
      have he : Function.update (mix s) i (v i)=mix (insert i s) := by
        funext k
        by_cases hki : k=i
        · subst k;simp [mix]
        · simp [mix,hki]
      change laurentUnitResidue (mix s)=laurentUnitResidue (Function.update (mix s) i (v i)) at hh
      rw [he] at hh
      exact hh.symm.trans ih
  have hh:=hMix Finset.univ
  have he : mix Finset.univ=v:=by funext k;simp [mix]
  rw [he] at hh
  exact hh.symm
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentCoordinateUnit {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    (MultivariateLaurent n R)ˣ where
  val:=AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) 1
  inv:=AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1
  val_inv:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
  inv_val:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
lemma laurentPartial_coordinate {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)=if i=j then 1 else 0 := by
  classical
  change laurentPartial j (AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [laurentPartial_single]
  by_cases hij : i=j
  · subst j
    simp [AddMonoidAlgebra.one_def]
  · simp [Finsupp.single_apply,hij]
lemma laurentCoordinate_jacobian {R : Type} [CommRing R] (n : ℕ) :
    laurentJacobian (fun i : Fin n=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
  classical
  change (Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))).det=1
  have hM : Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,laurentPartial_coordinate,Matrix.one_apply]
  rw [hM,Matrix.det_one]
lemma laurentCoordinate_inverse_product {R : Type} [CommRing R] (n : ℕ) :
    (∏ i : Fin n,(↑(laurentCoordinateUnit (R:=R) i)⁻¹ : MultivariateLaurent n R))=
      AddMonoidAlgebra.single (laurentResidueExponent n) 1 := by
  classical
  change (∏ i : Fin n,AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  · ext j
    simp [laurentResidueExponent_apply,Finsupp.single_apply]
  · simp
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_pole_monomial_residue_one_proof {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1)) :
    laurentResidue ((∏ i : Fin n,(↑(u i)⁻¹ : MultivariateLaurent n R))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=1 := by
  let v : Fin n → (MultivariateLaurent n R)ˣ:=fun i=>laurentCoordinateUnit (R:=R) i
  have hNil' : ∀ i,IsNilpotent (((u i*(v i)⁻¹ : (MultivariateLaurent n R)ˣ) : MultivariateLaurent n R)-1) := by
    intro i
    exact hNil i
  have hh:=laurent_unit_residue_nilpotent_invariant u v hNil'
  change laurentUnitResidue u=1
  rw [hh]
  change laurentResidue ((∏ i : Fin n,(↑(laurentCoordinateUnit (R:=R) i)⁻¹ : MultivariateLaurent n R))*
    laurentJacobian (fun i=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)))=1
  rw [laurentCoordinate_inverse_product,laurentCoordinate_jacobian,mul_one,laurentResidue_single]
  simp
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_monomial_residue_change_proof {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1))
    (m : Fin n → ℤ) :
    laurentResidue ((∏ i : Fin n,(↑(u i^(m i)) : MultivariateLaurent n R))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=
      if (∀ i,m i=-1) then 1 else 0 := by
  classical
  by_cases hm : ∀ i,m i=-1
  · rw [if_pos hm]
    simpa only [hm,zpow_neg_one] using laurent_pole_monomial_residue_one_proof u hNil
  · rw [if_neg hm]
    exact laurent_nonpole_monomial_residue_zero u m (not_forall.mp hm)
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentUnitExponentHom {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) :
    Multiplicative (Fin n →₀ ℤ) →* MultivariateLaurent n R where
  toFun e:=↑(∏ i : Fin n,u i^(e.toAdd i))
  map_one':=by simp
  map_mul':=by
    intro e f
    change (↑(∏ i : Fin n,u i^((e.toAdd+f.toAdd) i)) : MultivariateLaurent n R)=_
    simp only [Finsupp.add_apply,zpow_add,Finset.prod_mul_distrib,Units.val_mul]
noncomputable def laurentEvalUnits {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) :
    MultivariateLaurent n R →ₐ[R] MultivariateLaurent n R:=
  AddMonoidAlgebra.lift R (MultivariateLaurent n R) (Fin n →₀ ℤ) (laurentUnitExponentHom u)
lemma laurentEvalUnits_single {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (e : Fin n →₀ ℤ) (a : R) :
    laurentEvalUnits u (AddMonoidAlgebra.single e a)=
      a • (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R)) := by
  rw [laurentEvalUnits,AddMonoidAlgebra.lift_single]
  change a • (↑(∏ i : Fin n,u i^(e i)) : MultivariateLaurent n R)=_
  rw [Units.coe_prod]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_residue_change_proof {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1))
    (p : MultivariateLaurent n R) :
    laurentResidue (laurentEvalUnits u p*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=laurentResidue p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [map_add,add_mul,hp,hq]
  | single e a=>
    rw [laurentEvalUnits_single,smul_mul_assoc,map_smul,laurent_monomial_residue_change_proof u hNil,
      laurentResidue_single]
    have he : (∀ i : Fin n,e i=-1) ↔ e=laurentResidueExponent n := by
      constructor
      · intro h
        ext i
        exact (h i).trans (laurentResidueExponent_apply i).symm
      · rintro rfl i
        exact laurentResidueExponent_apply i
    simp only [he]
    split_ifs <;> simp [smul_eq_mul]
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentEvalUnits_apply {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (p : MultivariateLaurent n R) :
    laurentEvalUnits u p=p.coeff.sum (fun e a=>a •
      (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R))) := by
  rw [laurentEvalUnits,AddMonoidAlgebra.lift_apply]
  have he : ∀ (e : Fin n →₀ ℤ) (a : R),
      a • laurentUnitExponentHom u (Multiplicative.ofAdd e)=
        a • (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R)) := by
    intro e a
    change a • (↑(∏ i : Fin n,u i^(e i)) : MultivariateLaurent n R)=_
    rw [Units.coe_prod]
  simp only [he]
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_laurent_residue_change_proof {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1))
    (p : MultivariateLaurent n R) :
    laurentResidue ((p.coeff.sum (fun e a=>a •
      (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R))))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=laurentResidue p := by
  rw [←laurentEvalUnits_apply]
  exact laurent_residue_change_proof u hNil p
end APSCounting893.Main
end Component_21

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1))
    (p : MultivariateLaurent n R) :
    laurentResidue ((p.coeff.sum (fun e a=>a •
      (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R))))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=laurentResidue p := by
  exact finite_laurent_residue_change_proof u hNil p
