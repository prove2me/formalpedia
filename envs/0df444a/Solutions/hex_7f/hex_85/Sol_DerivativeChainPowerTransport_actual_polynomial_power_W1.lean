-- Prove2me | solution 1 for DerivativeChainPowerTransport.actual_polynomial_power_W1
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T05:57:53.201685+00:00
-- url     : https://prove2.me/submissions/b4b22156-250a-46b2-85be-726f73574506

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_bb.hex_4c.Def_DerivativeChainContinuation_EndpointCost
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_fc.hex_68.Def_DerivativeChainGini_DivisorRootTransport
import Definitions.hex_a3.hex_e1.Def_DerivativeChainGini_PairDropPolynomialPower
import Theorems.hex_20.hex_d7.Thm_DerivativeChainContinuation_finiteEndpointCost_lipschitz
import Theorems.hex_43.hex_91.Thm_DerivativeChainPrefixLaws_finite_linear_duality_of_min
import Theorems.hex_84.hex_8a.Thm_DerivativeChainPrefixLaws_nonnegative_linear_fiber_isCompact_of_bound
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section
attribute [local instance] Classical.propDecidable

theorem rootSum_coe (P : ℂ[X]) (f : ℂ → ℝ) : rootSum P f = ∑ i : P.roots, f (i:ℂ) := by
  symm
  change ((Finset.univ : Finset P.roots).val.map (fun i : P.roots => f (i:ℂ))).sum = _
  rw [Multiset.map_univ]
  rfl

theorem root_card (P : ℂ[X]) : Fintype.card P.roots = P.natDegree := by
  rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]

theorem product_root_coupling (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    UniformRootCoupling P Q (fun _ _ => (1/(P.natDegree:ℝ))*(1/(Q.natDegree:ℝ))) := by
  have hp : (P.natDegree:ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hq : (Q.natDegree:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  constructor
  · intro i j
    positivity
  constructor
  · intro i
    simp only [Finset.sum_const, Finset.card_univ, root_card, nsmul_eq_mul]
    field_simp
  · intro j
    simp only [Finset.sum_const, Finset.card_univ, root_card, nsmul_eq_mul]
    field_simp

end
end DerivativeChainDivisorAnchor

end

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section

theorem power_source_roots (P : ℂ[X]) (r : ℕ) : (powerSource P r).roots = r • P.roots := by
  simp only [powerSource, roots_pow]

theorem power_derivative (P Q : ℂ[X]) (n r : ℕ) (hD : P.derivative = C (n:ℂ)*Q) :
    (powerSource P r).derivative = C (r*n:ℂ)*powerChild P Q r := by
  simp only [powerSource, powerChild, derivative_pow, hD, map_mul]
  ring

end
end DerivativeChainDivisorAnchor

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem monicDerivative_natDegree (p : Polynomial ℂ) (hn : p.natDegree ≠ 0) :
    (monicDerivative p).natDegree = p.natDegree - 1 := by
  rw [monicDerivative, natDegree_C_mul (inv_ne_zero (by exact_mod_cast hn)),
    natDegree_derivative]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
noncomputable section

def rootExpectation (p : ℂ[X]) (f : ℂ → ℝ) : ℝ := rootSum p f/(p.natDegree:ℝ)

theorem actual_normalized_power_derivative (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    monicDerivative (p^M)=p^(M-1)*monicDerivative p := by
  have hdC : (p.natDegree:ℂ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hD : p.derivative=C (p.natDegree:ℂ)*monicDerivative p := by
    rw [monicDerivative,← mul_assoc,← C_mul,mul_inv_cancel₀ hdC,map_one,one_mul]
  have hp := power_derivative p (monicDerivative p) p.natDegree M hD
  change (p^M).derivative=C ((M:ℂ)*p.natDegree)*(p^(M-1)*monicDerivative p) at hp
  rw [monicDerivative,natDegree_pow,hp]
  push_cast
  rw [← mul_assoc,← C_mul,inv_mul_cancel₀ (mul_ne_zero hMC hdC),map_one,one_mul]

theorem actual_power_critical_roots (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    (monicDerivative (p^M)).roots=(M-1) • p.roots+(monicDerivative p).roots := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have hq : monicDerivative p ≠ 0 := by
    intro h
    have hdeg := monicDerivative_natDegree p (by omega)
    rw [h,natDegree_zero] at hdeg
    omega
  rw [actual_normalized_power_derivative p hd M hM,roots_mul (mul_ne_zero (pow_ne_zero _ hp) hq),roots_pow]

theorem power_root_sum (p : ℂ[X]) (M : ℕ) (f : ℂ → ℝ) :
    rootSum (p^M) f=(M:ℝ)*rootSum p f := by
  change rootSum (powerSource p M) f=_
  simp only [rootSum,power_source_roots,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]

theorem power_critical_root_sum (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootSum (monicDerivative (p^M)) f=(M-1:ℕ)*rootSum p f+rootSum (monicDerivative p) f := by
  simp only [rootSum,actual_power_critical_roots p hd M hM,Multiset.map_add,
    Multiset.sum_add,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]

theorem power_source_root_law (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootExpectation (p^M) f=rootExpectation p f := by
  unfold rootExpectation
  rw [power_root_sum,natDegree_pow]
  push_cast
  have hdR : (p.natDegree:ℝ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  field_simp

theorem power_critical_root_law (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootExpectation (monicDerivative (p^M)) f=
      ((M:ℝ)*p.natDegree-p.natDegree)/((M:ℝ)*p.natDegree-1)*rootExpectation p f+
      ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1)*rootExpectation (monicDerivative p) f := by
  have hMd : 2 ≤ p.natDegree*M := by nlinarith
  have hdR : (p.natDegree:ℝ) ≠ 0 := by exact_mod_cast (by omega : p.natDegree ≠ 0)
  have hd1R : (p.natDegree:ℝ)-1 ≠ 0 := by
    have h : (2:ℝ) ≤ p.natDegree := by exact_mod_cast hd
    linarith
  have hMd1R : (M:ℝ)*p.natDegree-1 ≠ 0 := by
    have h : (2:ℝ) ≤ p.natDegree*M := by exact_mod_cast hMd
    nlinarith
  unfold rootExpectation
  rw [power_critical_root_sum p hd M hM,monicDerivative_natDegree p (by omega),
    monicDerivative_natDegree (p^M) (by rw [natDegree_pow]; exact Nat.mul_ne_zero (by omega) (by omega)),natDegree_pow]
  rw [Nat.cast_sub (by omega : 1 ≤ p.natDegree),Nat.cast_sub (by nlinarith : 1 ≤ M*p.natDegree),Nat.cast_sub hM]
  push_cast
  field_simp <;> ring

theorem power_critical_root_law_convex (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    let t := ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1);
    rootExpectation (monicDerivative (p^M)) f=
      (1-t)*rootExpectation p f+t*rootExpectation (monicDerivative p) f := by
  dsimp only
  rw [power_critical_root_law p hd M hM]
  have hMd : 2 ≤ p.natDegree*M := by nlinarith
  have hn : (M:ℝ)*p.natDegree-1 ≠ 0 := by
    have h : (2:ℝ) ≤ p.natDegree*M := by exact_mod_cast hMd
    nlinarith
  field_simp <;> ring

theorem power_mixture_coefficient (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    0 < ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1) ∧
      ((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1) ≤ 1 := by
  have hdR : (2:ℝ) ≤ p.natDegree := by exact_mod_cast hd
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hden : 0 < (M:ℝ)*p.natDegree-1 := by nlinarith
  constructor
  · exact div_pos (by linarith) hden
  · apply (div_le_one hden).2
    nlinarith

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation

theorem finiteEndpointCost_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (x : ι → ℂ) (v : ℂ) :
    ∃ i, finiteEndpointCost c x v = c i + ‖x i-v‖ := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => c i+‖x i-v‖) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · apply ciInf_le
    exact ⟨c i+‖x i-v‖, by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ j)⟩
  · exact le_ciInf fun j => hi j (Finset.mem_univ j)

theorem finiteEndpointCost_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (x : ι → ℂ) (v : ℂ) (i : ι) :
    finiteEndpointCost c x v ≤ c i+‖x i-v‖ := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => c j+‖x j-v‖) Finset.univ_nonempty
  apply ciInf_le
  exact ⟨c j+‖x j-v‖, by rintro _ ⟨k,rfl⟩; exact hj k (Finset.mem_univ k)⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem nonnegative_linear_min_of_bound {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (c B w0 : ι → ℝ)
    (hw0 : ∀ i,0 ≤ w0 i) (hA0 : A w0=b)
    (hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=b → ∀ i,w i ≤ B i) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ A p=b ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → (∑ i,p i*c i) ≤ ∑ i,q i*c i := by
  obtain ⟨p,hp,hmin⟩ := (nonnegative_linear_fiber_isCompact_of_bound A b B hbound).exists_isMinOn
    ⟨w0,hw0,hA0⟩ (show ContinuousOn (fun w : ι → ℝ => ∑ i,w i*c i)
      {w | (∀ i,0 ≤ w i) ∧ A w=b} by fun_prop)
  exact ⟨p,hp.1,hp.2,fun q hq hAq => hmin ⟨hq,hAq⟩⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainPrefixLaws
namespace DerivativeChainPowerTransport
noncomputable section

def rootMarginalMap (P Q : ℂ[X]) :
    ((P.roots × Q.roots) → ℝ) →ₗ[ℝ] ((P.roots → ℝ) × (Q.roots → ℝ)) where
  toFun p := (fun i => ∑ j,p (i,j),fun j => ∑ i,p (i,j))
  map_add' p q := by ext i <;> simp [Finset.sum_add_distrib]
  map_smul' c p := by ext i <;> simp [Finset.mul_sum]

theorem rootExpectation_coe (p : ℂ[X]) (f : ℂ → ℝ) :
    rootExpectation p f=∑ i : p.roots,(1/(p.natDegree:ℝ))*f i := by
  rw [rootExpectation,rootSum_coe,← Finset.mul_sum]
  ring

theorem root_transport_minimum (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ q : P.roots → Q.roots → ℝ,UniformRootCoupling P Q q ∧
      ∀ v,UniformRootCoupling P Q v → uniformRootTransportCost P Q q ≤ uniformRootTransportCost P Q v := by
  classical
  let b : (P.roots → ℝ) × (Q.roots → ℝ) :=
    (fun _ => 1/(P.natDegree:ℝ),fun _ => 1/(Q.natDegree:ℝ))
  let p0 : P.roots × Q.roots → ℝ := fun _ => (1/(P.natDegree:ℝ))*(1/(Q.natDegree:ℝ))
  have hprod := product_root_coupling P Q hP hQ
  have h0 : ∀ ij,0 ≤ p0 ij := fun ij => hprod.1 ij.1 ij.2
  have hA0 : rootMarginalMap P Q p0=b := by
    apply Prod.ext <;> funext i
    · exact hprod.2.1 i
    · exact hprod.2.2 i
  have hbound : ∀ p : P.roots × Q.roots → ℝ,
      (∀ ij,0 ≤ p ij) → rootMarginalMap P Q p=b → ∀ ij,p ij ≤ 1 := by
    intro p hp hA ij
    have hr : (∑ j,p (ij.1,j))=1/(P.natDegree:ℝ) := congrFun (congrArg Prod.fst hA) ij.1
    have hi := Finset.single_le_sum (fun j _ => hp (ij.1,j)) (Finset.mem_univ ij.2)
    have hb : 1/(P.natDegree:ℝ) ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hP : (0:ℝ) < P.natDegree)).2
      exact_mod_cast hP
    exact hi.trans (hr.trans_le hb)
  obtain ⟨p,hp,hA,hmin⟩ := nonnegative_linear_min_of_bound (rootMarginalMap P Q) b
    (fun ij => ‖(ij.1:ℂ)-(ij.2:ℂ)‖) (fun _ => 1) p0 h0 hA0 hbound
  let q : P.roots → Q.roots → ℝ := fun i j => p (i,j)
  have hq : UniformRootCoupling P Q q := by
    refine ⟨(fun i j => hp (i,j)),?_,?_⟩
    · intro i; exact congrFun (congrArg Prod.fst hA) i
    · intro j; exact congrFun (congrArg Prod.snd hA) j
  refine ⟨q,hq,?_⟩
  intro v hv
  have hvA : rootMarginalMap P Q (fun ij => v ij.1 ij.2)=b := by
    apply Prod.ext <;> funext i
    · exact hv.2.1 i
    · exact hv.2.2 i
  have h := hmin (fun ij => v ij.1 ij.2) (fun ij => hv.1 ij.1 ij.2) hvA
  simpa only [Fintype.sum_prod_type,q,uniformRootTransportCost] using h

theorem root_transport_attained (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ q : P.roots → Q.roots → ℝ,UniformRootCoupling P Q q ∧
      uniformRootTransportCost P Q q=uniformRootW1 P Q := by
  obtain ⟨q,hq,hmin⟩ := root_transport_minimum P Q hP hQ
  refine ⟨q,hq,?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨q,hq,rfl⟩,?_⟩
  rintro t ⟨v,hv,rfl⟩
  exact hmin v hv

theorem root_coupling_test_bound (P Q : ℂ[X]) (q : P.roots → Q.roots → ℝ)
    (hq : UniformRootCoupling P Q q) (f : ℂ → ℝ)
    (hf : ∀ z w,|f z-f w| ≤ ‖z-w‖) :
    rootExpectation P f-rootExpectation Q f ≤ uniformRootTransportCost P Q q := by
  have hp : rootExpectation P f=∑ i,∑ j,q i j*f i := by
    rw [rootExpectation_coe]
    simp only [← Finset.sum_mul,hq.2.1]
  have ht : rootExpectation Q f=∑ i,∑ j,q i j*f j := by
    rw [rootExpectation_coe,Finset.sum_comm]
    simp only [← Finset.sum_mul,hq.2.2]
  rw [hp,ht,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf i j)) (hq.1 i j)

theorem root_W1_test_bound (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree)
    (f : ℂ → ℝ) (hf : ∀ z w,|f z-f w| ≤ ‖z-w‖) :
    rootExpectation P f-rootExpectation Q f ≤ uniformRootW1 P Q := by
  obtain ⟨q,hq,hcost⟩ := root_transport_attained P Q hP hQ
  rw [← hcost]
  exact root_coupling_test_bound P Q q hq f hf

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainPrefixLaws
namespace DerivativeChainPowerTransport
noncomputable section

theorem root_transport_dual_slots (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ (α : P.roots → ℝ) (β : Q.roots → ℝ),
      (∀ i j,α i+β j ≤ ‖(i:ℂ)-(j:ℂ)‖) ∧
      (∑ i,(1/(P.natDegree:ℝ))*α i)+(∑ j,(1/(Q.natDegree:ℝ))*β j)=uniformRootW1 P Q := by
  classical
  obtain ⟨q,hq,hmin⟩ := root_transport_minimum P Q hP hQ
  let b : (P.roots → ℝ) × (Q.roots → ℝ) :=
    (fun _ => 1/(P.natDegree:ℝ),fun _ => 1/(Q.natDegree:ℝ))
  let p : P.roots × Q.roots → ℝ := fun ij => q ij.1 ij.2
  let p0 : P.roots × Q.roots → ℝ := fun _ => (1/(P.natDegree:ℝ))*(1/(Q.natDegree:ℝ))
  let c := costLinearMap (fun ij : P.roots × Q.roots => ‖(ij.1:ℂ)-(ij.2:ℂ)‖)
  have hAp : rootMarginalMap P Q p=b := by
    apply Prod.ext <;> funext i
    · exact hq.2.1 i
    · exact hq.2.2 i
  have hprod := product_root_coupling P Q hP hQ
  have hA0 : rootMarginalMap P Q p0=b := by
    apply Prod.ext <;> funext i
    · exact hprod.2.1 i
    · exact hprod.2.2 i
  have hpos : ∀ ij,0 < p0 ij := by
    intro ij
    dsimp [p0]
    exact mul_pos (div_pos zero_lt_one (by exact_mod_cast hP)) (div_pos zero_lt_one (by exact_mod_cast hQ))
  have hpmin : ∀ v : P.roots × Q.roots → ℝ,(∀ ij,0 ≤ v ij) → rootMarginalMap P Q v=b → c p ≤ c v := by
    intro v hv hAv
    have hvc : UniformRootCoupling P Q (fun i j => v (i,j)) := by
      refine ⟨(fun i j => hv (i,j)),?_,?_⟩
      · intro i; exact congrFun (congrArg Prod.fst hAv) i
      · intro j; exact congrFun (congrArg Prod.snd hAv) j
    simpa only [c,costLinearMap,LinearMap.coe_mk,AddHom.coe_mk,p,Fintype.sum_prod_type,uniformRootTransportCost] using hmin _ hvc
  obtain ⟨y,hyb,hy⟩ := finite_linear_duality_of_min (rootMarginalMap P Q) c b p p0
    (fun ij => hq.1 ij.1 ij.2) hAp hA0 hpos hpmin
  let α : P.roots → ℝ := fun i => y (Pi.single i 1,0)
  let β : Q.roots → ℝ := fun j => y (0,Pi.single j 1)
  have hunit (i : P.roots) (j : Q.roots) :
      rootMarginalMap P Q (Pi.single (i,j) 1)=(Pi.single i 1,Pi.single j 1) := by
    apply Prod.ext
    · funext k
      by_cases h : i=k
      · subst k
        simp only [rootMarginalMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq,
          true_and,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      · simp [rootMarginalMap,Pi.single_apply,Prod.mk.injEq,h,eq_comm]
    · funext k
      by_cases h : j=k
      · subst k
        simp only [rootMarginalMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq,
          and_true,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      · simp [rootMarginalMap,Pi.single_apply,Prod.mk.injEq,h,eq_comm]
  have hineq (i : P.roots) (j : Q.roots) : α i+β j ≤ ‖(i:ℂ)-(j:ℂ)‖ := by
    have h := hy (Pi.single (i,j) 1) (by intro ij; simp [Pi.single_apply]; split_ifs <;> norm_num)
    rw [hunit] at h
    have he : ((Pi.single i (1:ℝ) : P.roots → ℝ),(Pi.single j (1:ℝ) : Q.roots → ℝ))=
        ((Pi.single i 1,0) : (P.roots → ℝ) × (Q.roots → ℝ))+
        ((0,Pi.single j 1) : (P.roots → ℝ) × (Q.roots → ℝ)) := by simp
    rw [he,map_add] at h
    simpa only [α,β,c,costLinearMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  have hbrepr : b=(∑ i : P.roots,(1/(P.natDegree:ℝ)) • ((Pi.single i 1,0) : (P.roots → ℝ) × (Q.roots → ℝ)))+
      ∑ j : Q.roots,(1/(Q.natDegree:ℝ)) • ((0,Pi.single j 1) : (P.roots → ℝ) × (Q.roots → ℝ)) := by
    apply Prod.ext <;> funext k <;> simp [b,Finset.sum_apply,Pi.single_apply,eq_comm,Prod.fst_sum,Prod.snd_sum]
  have hcost : c p=uniformRootTransportCost P Q q := by
    simp only [c,costLinearMap,LinearMap.coe_mk,AddHom.coe_mk,p,Fintype.sum_prod_type,uniformRootTransportCost]
  have hW : uniformRootTransportCost P Q q=uniformRootW1 P Q := by
    symm
    apply IsLeast.csInf_eq
    exact ⟨⟨q,hq,rfl⟩,fun t ht => by obtain ⟨v,hv,rfl⟩ := ht; exact hmin v hv⟩
  refine ⟨α,β,hineq,?_⟩
  calc
    _ = y b := by
      rw [hbrepr,map_add,map_sum,map_sum]
      simp only [map_smul,smul_eq_mul,α,β]
    _ = c p := hyb
    _ = uniformRootW1 P Q := hcost.trans hW

theorem root_W1_lipschitz_dual (P Q : ℂ[X]) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ f : ℂ → ℝ,(∀ z w,|f z-f w| ≤ ‖z-w‖) ∧
      rootExpectation P f-rootExpectation Q f=uniformRootW1 P Q := by
  classical
  letI : Nonempty Q.roots := Fintype.card_pos_iff.mp (by rw [root_card]; exact hQ)
  obtain ⟨α,β,hineq,hobj⟩ := root_transport_dual_slots P Q hP hQ
  let f : ℂ → ℝ := finiteEndpointCost (fun j : Q.roots => -β j) (fun j => (j:ℂ))
  have hf : ∀ z w,|f z-f w| ≤ ‖z-w‖ := finiteEndpointCost_lipschitz _ _
  have hα (i : P.roots) : α i ≤ f i := by
    obtain ⟨j,hj⟩ := finiteEndpointCost_attained (fun j : Q.roots => -β j) (fun j => (j:ℂ)) (i:ℂ)
    change f i= -β j+‖(j:ℂ)-(i:ℂ)‖ at hj
    rw [hj,norm_sub_rev (j:ℂ) (i:ℂ)]
    linarith [hineq i j]
  have hβ (j : Q.roots) : f j ≤ -β j := by
    have h := finiteEndpointCost_le (fun j : Q.roots => -β j) (fun j => (j:ℂ)) (j:ℂ) j
    simpa only [sub_self,norm_zero,add_zero] using h
  have hleft : (∑ i,(1/(P.natDegree:ℝ))*α i) ≤ rootExpectation P f := by
    rw [rootExpectation_coe]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hα i) (by positivity))
  have hright : rootExpectation Q f ≤ -(∑ j,(1/(Q.natDegree:ℝ))*β j) := by
    rw [rootExpectation_coe,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hβ j) (by positivity : 0 ≤ 1/(Q.natDegree:ℝ))
  refine ⟨f,hf,le_antisymm (root_W1_test_bound P Q hP hQ f hf) ?_⟩
  linarith

end
end DerivativeChainPowerTransport

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
noncomputable section

theorem power_root_law_difference (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) (f : ℂ → ℝ) :
    rootExpectation (p^M) f-rootExpectation (monicDerivative (p^M)) f=
      (((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1))*
        (rootExpectation p f-rootExpectation (monicDerivative p) f) := by
  rw [power_source_root_law p hd M hM,power_critical_root_law_convex p hd M hM]
  ring

theorem actual_polynomial_power_W1 (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    uniformRootW1 (p^M) (monicDerivative (p^M))=
      (((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1))*uniformRootW1 p (monicDerivative p) := by
  have hp : 0 < p.natDegree := by omega
  have hq : 0 < (monicDerivative p).natDegree := by rw [monicDerivative_natDegree p (by omega)]; omega
  have hMd : 2 ≤ M*p.natDegree := by nlinarith
  have hpM : 0 < (p^M).natDegree := by rw [natDegree_pow]; positivity
  have hqM : 0 < (monicDerivative (p^M)).natDegree := by
    rw [monicDerivative_natDegree (p^M) (by omega),natDegree_pow]
    omega
  have ht := (power_mixture_coefficient p hd M hM).1.le
  obtain ⟨f,hf,hbase⟩ := root_W1_lipschitz_dual p (monicDerivative p) hp hq
  obtain ⟨g,hg,hpow⟩ := root_W1_lipschitz_dual (p^M) (monicDerivative (p^M)) hpM hqM
  apply le_antisymm
  · rw [← hpow,power_root_law_difference p hd M hM]
    exact mul_le_mul_of_nonneg_left (root_W1_test_bound p (monicDerivative p) hp hq g hg) ht
  · rw [← hbase,← power_root_law_difference p hd M hM]
    exact root_W1_test_bound (p^M) (monicDerivative (p^M)) hpM hqM f hf

end
end DerivativeChainPowerTransport

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
open DerivativeChainPowerTransport

theorem solution (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    uniformRootW1 (p^M) (monicDerivative (p^M))=
      (((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1))*uniformRootW1 p (monicDerivative p) := by
  exact DerivativeChainPowerTransport.actual_polynomial_power_W1 p hd M hM
