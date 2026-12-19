-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_local_reach_extension
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:00:05.807976+00:00
-- url     : https://prove2.me/submissions/68446094-19a9-4197-b192-e2f8dc9aa4f7

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_e6.hex_83.Thm_DerivativeChainContinuation_finite_weighted_variance
import Theorems.hex_33.hex_67.Thm_DerivativeChainPrefixLaws_bounded_fiber_concave_min_sparse
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChain


theorem rootProbability_nonneg (P : ℂ[X]) (z : ℂ) (w : P.roots.toFinset) :
    0 ≤ rootProbability P z w := by
  exact div_nonneg (P.derivRootWeight_nonneg z w)
    (Finset.sum_nonneg fun v _ => P.derivRootWeight_nonneg z v)

theorem sum_rootProbability {P : ℂ[X]} (hP : 0 < P.degree) (z : ℂ) :
    ∑ w : P.roots.toFinset, rootProbability P z w = 1 := by
  classical
  simp only [rootProbability, ← Finset.sum_div, Finset.sum_coe_sort]
  exact div_self (Polynomial.sum_derivRootWeight_pos hP z).ne'

theorem rootProbability_mean {P : ℂ[X]} {z : ℂ}
    (hP : 0 < P.degree) (hz : P.derivative.eval z = 0) :
    ∑ w : P.roots.toFinset, rootProbability P z w • (w : ℂ) = z := by
  classical
  simp only [rootProbability, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  rw [Finset.sum_coe_sort P.roots.toFinset
    (fun w : ℂ => P.derivRootWeight z w • w)]
  exact (Polynomial.eq_centerMass_of_eval_derivative_eq_zero hP hz).symm

theorem rootProbability_support {P : ℂ[X]} (hP : 0 < P.degree)
    (w : P.roots.toFinset) : P.eval (w : ℂ) = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  exact (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp w.property)


end DerivativeChain



open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChainPrivate


end DerivativeChainPrivate


end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem fractional_normalized_max_three {ι : Type} [Fintype ι]
    (d : ι → ℂ) (r c p0 : ι → ℝ) (hr : ∀ i,0<r i)
    (hp0 : ∀ i,0 ≤ p0 i) (hs0 : ∑ i,p0 i*r i=1) (hm0 : ∑ i,(p0 i:ℂ)*d i=0) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ (∑ i,p i*r i=1) ∧ (∑ i,(p i:ℂ)*d i=0) ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → (∑ i,q i*r i=1) →
        (∑ i,(q i:ℂ)*d i=0) → (∑ i,q i*c i) ≤ ∑ i,p i*c i := by
  let A : (ι → ℝ) →ₗ[ℝ] (ℝ × ℂ) :=
    (costLinearMap r).prod ((LinearMap.snd ℝ ℝ ℂ).comp (balanceMap d))
  have hA0 : A p0=(1,0) := by apply Prod.ext <;> assumption
  have hb : ∀ p : ι → ℝ,(∀ i,0 ≤ p i) → A p=(1,0) → ∀ i,p i ≤ 1/r i := by
    intro p hp hA i
    have hs : (∑ j,p j*r j)=1 := congrArg Prod.fst hA
    have H := Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (hr j).le) (Finset.mem_univ i)
    rw [hs] at H
    exact (le_div_iff₀ (hr i)).2 H
  let f : (ι → ℝ) →ₗ[ℝ] ℝ := costLinearMap (fun i => -c i)
  have hconv : Convex ℝ {p : ι → ℝ | (∀ i,0 ≤ p i) ∧ A p=(1,0)} := by
    intro p hp q hq s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i)) (mul_nonneg ht (hq.1 i)),?_⟩
    simp only [map_add,map_smul,hp.2,hq.2,← add_smul,hst,one_smul]
  have hconc : ConcaveOn ℝ {p : ι → ℝ | (∀ i,0 ≤ p i) ∧ A p=(1,0)} f := by
    refine ⟨hconv,?_⟩
    intro p hp q hq s t hs ht hst
    simp only [map_add,map_smul,le_refl]
  obtain ⟨p,hp,hAp,hcard,hmin⟩ := bounded_fiber_concave_min_sparse A (1,0) (fun i => 1/r i)
    p0 ⟨hp0,hA0⟩ hb f f.continuous_of_finiteDimensional hconc
  have hdim : Module.finrank ℝ (ℝ × ℂ)=3 := by simp [Module.finrank_prod]
  refine ⟨p,hp,congrArg Prod.fst hAp,congrArg Prod.snd hAp,hdim ▸ hcard,?_⟩
  intro q hq hqr hqd
  have H := hmin q hq (by apply Prod.ext <;> assumption)
  change (∑ i,p i*(-c i)) ≤ ∑ i,q i*(-c i) at H
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] using H

theorem local_cost_gap_identity {ι : Type} [Fintype ι] (y : ι → ℂ) (x u : ℂ)
    (p : ι → ℝ) (hp : BalancedWeights y x p) (A K : ℝ) :
    (∑ i,p i*((A+‖y i-x‖)^2-K*‖y i-u‖^2))-(A^2-K*‖x-u‖^2)=
      2*A*localMeanDistance y x p-(K-1)*localSquareDistance y x p := by
  have hv := finite_weighted_variance p y x u hp.2.1 hp.2.2
  have he (i : ι) : p i*((A+‖y i-x‖)^2-K*‖y i-u‖^2)=
      A^2*p i+2*A*(p i*‖y i-x‖)+p i*‖y i-x‖^2-K*(p i*‖y i-u‖^2) := by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hp.2.1,mul_one,hv,
    localMeanDistance,localSquareDistance]
  ring

theorem local_cost_gap_of_ratio {ι : Type} [Fintype ι] (y : ι → ℂ) (x u : ℂ)
    (p : ι → ℝ) (hp : BalancedWeights y x p) (hmean : 0<localMeanDistance y x p)
    (A K : ℝ) (hreach : 2*A ≤ (K-1)*(localSquareDistance y x p/localMeanDistance y x p)) :
    (∑ i,p i*((A+‖y i-x‖)^2-K*‖y i-u‖^2)) ≤ A^2-K*‖x-u‖^2 := by
  have H := mul_le_mul_of_nonneg_right hreach hmean.le
  have he : (K-1)*(localSquareDistance y x p/localMeanDistance y x p)*localMeanDistance y x p=
      (K-1)*localSquareDistance y x p := by field_simp
  rw [he] at H
  have hg := local_cost_gap_identity y x u p hp A K
  nlinarith

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem nonnegative_radial_one_mass_pos {ι : Type} [Fintype ι] (p r : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i*r i=1) : 0<∑ i,p i := by
  have hmass : 0 ≤ ∑ i,p i := Finset.sum_nonneg (fun i _ => hp i)
  by_contra hnot
  have hz : (∑ i,p i)=0 := le_antisymm (le_of_not_gt hnot) hmass
  have he (i : ι) : p i=0 := by
    have H := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    rw [hz] at H
    exact le_antisymm H (hp i)
  simp only [he,zero_mul,Finset.sum_const_zero] at hs
  norm_num at hs

theorem local_reach_sparse_max {ι : Type} [Fintype ι]
    (y : ι → ℂ) (x : ℂ) (p0 : ι → ℝ) (hp0 : BalancedWeights y x p0)
    (hD0 : 0<localMeanDistance y x p0) :
    ∃ p : ι → ℝ,BalancedWeights y x p ∧ 0<localMeanDistance y x p ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧
      ∀ q : ι → ℝ,BalancedWeights y x q → 0<localMeanDistance y x q →
        localSquareDistance y x q/localMeanDistance y x q ≤ localSquareDistance y x p/localMeanDistance y x p := by
  classical
  let d : ι → ℂ := fun i => y i-x
  let J := {i : ι // d i ≠ 0}
  have hdropR (f : ι → ℝ) : (∑ j : J,f j.val*‖d j.val‖)=∑ i,f i*‖d i‖ := by
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro i hi
      have hz : d i=0 := by by_contra h; exact hi ⟨⟨i,h⟩,rfl⟩
      simp [hz]
    · intro j; rfl
  have hdropC (f : ι → ℝ) : (∑ j : J,(f j.val:ℂ)*d j.val)=∑ i,(f i:ℂ)*d i := by
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro i hi
      have hz : d i=0 := by by_contra h; exact hi ⟨⟨i,h⟩,rfl⟩
      simp [hz]
    · intro j; rfl
  have hcenter (q : ι → ℝ) (hq : BalancedWeights y x q) : (∑ i,(q i:ℂ)*d i)=0 := by
    simp only [d,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hq.2.2,← Complex.ofReal_sum,hq.2.1,Complex.ofReal_one,one_mul,sub_self]
  let μ0 : J → ℝ := fun j => p0 j.val/localMeanDistance y x p0
  have hμ0 : ∀ j,0 ≤ μ0 j := fun j => div_nonneg (hp0.1 j.val) hD0.le
  have hμ0R : (∑ j : J,μ0 j*‖d j.val‖)=1 := by
    simp only [μ0,div_mul_eq_mul_div,← Finset.sum_div,hdropR]
    exact div_self hD0.ne'
  have hμ0C : (∑ j : J,(μ0 j:ℂ)*d j.val)=0 := by
    simp only [μ0,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,hdropC,hcenter p0 hp0,zero_div]
  obtain ⟨μ,hμ,hμR,hμC,hcard,hmax⟩ := fractional_normalized_max_three
    (fun j : J => d j.val) (fun j : J => ‖d j.val‖) (fun j : J => ‖d j.val‖^2) μ0
    (fun j => norm_pos_iff.mpr j.property) hμ0 hμ0R hμ0C
  let w : ι → ℝ := fun i => if hi : d i ≠ 0 then μ ⟨i,hi⟩ else 0
  have hw : ∀ i,0 ≤ w i := by
    intro i
    by_cases hi : d i ≠ 0
    · simpa only [w,dif_pos hi] using hμ ⟨i,hi⟩
    · simp only [w,dif_neg hi]
      exact le_rfl
  have hpushR (f : ι → ℝ) : (∑ i,w i*f i)=∑ j : J,μ j*f j.val := by
    symm
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro i hi
      have hz : ¬d i ≠ 0 := fun h => hi ⟨⟨i,h⟩,rfl⟩
      simp [w,hz]
    · intro j; simp [w,j.property]
  have hpushC (f : ι → ℂ) : (∑ i,(w i:ℂ)*f i)=∑ j : J,(μ j:ℂ)*f j.val := by
    symm
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro i hi
      have hz : ¬d i ≠ 0 := fun h => hi ⟨⟨i,h⟩,rfl⟩
      simp [w,hz]
    · intro j; simp [w,j.property]
  have hwR : (∑ i,w i*‖d i‖)=1 := (hpushR _).trans hμR
  have hwC : (∑ i,(w i:ℂ)*d i)=0 := (hpushC _).trans hμC
  let S : ℝ := ∑ i,w i
  have hS : 0<S := nonnegative_radial_one_mass_pos w (fun i => ‖d i‖) hw hwR
  let p : ι → ℝ := fun i => w i/S
  have hp : BalancedWeights y x p := by
    refine ⟨fun i => div_nonneg (hw i) hS.le,?_,?_⟩
    · simp only [p,← Finset.sum_div]
      exact div_self hS.ne'
    · have he : (∑ i,(w i:ℂ)*y i)=(S:ℂ)*x := by
        dsimp only [d] at hwC
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Complex.ofReal_sum] at hwC
        exact sub_eq_zero.mp hwC
      simp only [p,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,he]
      exact mul_div_cancel_left₀ x (by exact_mod_cast hS.ne')
  have hpR : localMeanDistance y x p=1/S := by
    simp only [localMeanDistance,p,div_mul_eq_mul_div,← Finset.sum_div]
    exact congrArg (fun t : ℝ => t/S) hwR
  have hpD : 0<localMeanDistance y x p := by rw [hpR]; positivity
  have hpRatio : localSquareDistance y x p/localMeanDistance y x p=∑ j : J,μ j*‖d j.val‖^2 := by
    rw [hpR]
    simp only [localSquareDistance,p,div_mul_eq_mul_div,← Finset.sum_div]
    rw [hpushR]
    field_simp [hS.ne'] <;> rfl
  have hsupport (i : {i : ι // p i ≠ 0}) : d i.val ≠ 0 := by
    intro hi
    exact i.property (by simp [p,w,hi])
  let lift : {i : ι // p i ≠ 0} → {j : J // μ j ≠ 0} := fun i =>
    ⟨⟨i.val,hsupport i⟩,by
      intro hzero
      apply i.property
      simp only [p,w,dif_pos (hsupport i),hzero,zero_div]⟩
  have hlift : Function.Injective lift := by
    intro i j H
    exact Subtype.ext (congrArg (fun k : {j : J // μ j ≠ 0} => k.val.val) H)
  refine ⟨p,hp,hpD,(Fintype.card_le_of_injective lift hlift).trans hcard,?_⟩
  intro q hq hDq
  let ν : J → ℝ := fun j => q j.val/localMeanDistance y x q
  have hν : ∀ j,0 ≤ ν j := fun j => div_nonneg (hq.1 j.val) hDq.le
  have hνR : (∑ j : J,ν j*‖d j.val‖)=1 := by
    simp only [ν,div_mul_eq_mul_div,← Finset.sum_div,hdropR]
    exact div_self hDq.ne'
  have hνC : (∑ j : J,(ν j:ℂ)*d j.val)=0 := by
    simp only [ν,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,hdropC,hcenter q hq,zero_div]
  have hdropSq : (∑ j : J,q j.val*‖d j.val‖^2)=localSquareDistance y x q := by
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro i hi
      have hz : d i=0 := by by_contra h; exact hi ⟨⟨i,h⟩,rfl⟩
      change q i*‖d i‖^2=0
      rw [hz]
      simp
    · intro j; rfl
  rw [hpRatio]
  have H := hmax ν hν hνR hνC
  simpa only [ν,div_mul_eq_mul_div,← Finset.sum_div,hdropSq] using H

theorem localReach_attained_three {ι : Type} [Fintype ι]
    (y : ι → ℂ) (x : ℂ) (p0 : ι → ℝ) (hp0 : BalancedWeights y x p0)
    (hD0 : 0<localMeanDistance y x p0) :
    ∃ p : ι → ℝ,BalancedWeights y x p ∧ 0<localMeanDistance y x p ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧ localReach y x=localSquareDistance y x p/localMeanDistance y x p := by
  obtain ⟨p,hp,hD,hcard,hmax⟩ := local_reach_sparse_max y x p0 hp0 hD0
  have hgreat : IsGreatest (localReachValues y x) (localSquareDistance y x p/localMeanDistance y x p) := by
    refine ⟨⟨p,hp,hD,rfl⟩,?_⟩
    rintro t ⟨q,hq,hDq,rfl⟩
    exact hmax q hq hDq
  exact ⟨p,hp,hD,hcard,hgreat.csSup_eq⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem root_multiset_sum {M : Type} [AddCommMonoid M] (P : ℂ[X]) (f : ℂ → M) :
    (P.roots.map f).sum = ∑ w ∈ P.roots.toFinset, P.rootMultiplicity w • f w := by
  simpa only [Polynomial.count_roots] using Finset.sum_multiset_map_count P.roots f

theorem inverse_square_normalizer (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0) :
    (∑ w ∈ P.roots.toFinset, P.derivRootWeight x w)=inverseSquareSum P.roots x := by
  rw [inverseSquareSum,root_multiset_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Polynomial.derivRootWeight,if_neg hx,nsmul_eq_mul,norm_sub_rev x w,div_eq_mul_inv]

theorem inverse_square_sum_positive (P : ℂ[X]) (hP : 0 < P.degree) (x : ℂ)
    (hx : P.eval x ≠ 0) : 0 < inverseSquareSum P.roots x := by
  have h := Polynomial.sum_derivRootWeight_pos hP x
  rwa [inverse_square_normalizer P x hx] at h

theorem root_probability_nonstationary (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : P.roots.toFinset) :
    DerivativeChain.rootProbability P x w =
      ((P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖^2)/inverseSquareSum P.roots x := by
  rw [DerivativeChain.rootProbability,inverse_square_normalizer P x hx,
    Polynomial.derivRootWeight,if_neg hx,norm_sub_rev x (w:ℂ)]

theorem nonstationary_root_distance_pos (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : ℂ) (hw : w ∈ P.roots) : 0 < ‖w-x‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hwe : w=x := sub_eq_zero.mp he
  have hroot := (Polynomial.mem_roots'.mp hw).2
  rw [hwe] at hroot
  exact hx hroot

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem inverse_square_radial_moment {ι : Type*} [Fintype ι]
    (m w : ι → ℝ) (z : ι → ℂ) (x : ℂ) (S : ℝ) (hS : S ≠ 0)
    (hd : ∀ i,z i-x ≠ 0) (hw : ∀ i,w i=(m i/‖z i-x‖^2)/S) :
    (∑ i,w i*‖z i-x‖^2)=(∑ i,m i)/S := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hr : ‖z i-x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd i))
  rw [hw i]
  field_simp [norm_ne_zero_iff.mpr (hd i),hS]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
noncomputable section

theorem root_multiplicity_sum (P : ℂ[X]) :
    (∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ))=(P.natDegree:ℝ) := by
  have H := root_multiset_sum P (fun _ : ℂ => (1:ℝ))
  have hc : P.roots.card=P.natDegree := (splits_iff_card_roots.mp (IsAlgClosed.splits P))
  calc
    _ = ∑ w ∈ P.roots.toFinset,(P.rootMultiplicity w:ℝ) :=
      Finset.sum_coe_sort P.roots.toFinset (fun w : ℂ => (P.rootMultiplicity w:ℝ))
    _ = _ := by simpa only [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one,hc] using H.symm

theorem root_inverse_square_radial_moment (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hx : P.eval x ≠ 0) :
    (∑ w : P.roots.toFinset,DerivativeChain.rootProbability P x w*‖(w:ℂ)-x‖^2)=
      (P.natDegree:ℝ)/inverseSquareSum P.roots x := by
  have hS := inverse_square_sum_positive P hP x hx
  have hd (w : P.roots.toFinset) : (w:ℂ)-x ≠ 0 := norm_pos_iff.mp
    (nonstationary_root_distance_pos P x hx (w:ℂ) (Multiset.mem_toFinset.mp w.property))
  have H := inverse_square_radial_moment (fun w : P.roots.toFinset => (P.rootMultiplicity (w:ℂ):ℝ))
    (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x
    (inverseSquareSum P.roots x) hS.ne' hd (root_probability_nonstationary P x hx)
  rwa [root_multiplicity_sum P] at H

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem complex_chainCost_snoc {n : ℕ} (z : Fin (n+1) → ℂ) (v : ℂ) :
    chainCost (Fin.snoc z v)=chainCost z+‖v-z (Fin.last n)‖ := by
  change (∑ i : Fin (n+1), ‖(Fin.snoc z v : Fin (n+2) → ℂ) i.succ-(Fin.snoc z v : Fin (n+2) → ℂ) i.castSucc‖)=
    (∑ i : Fin n, ‖z i.succ-z i.castSucc‖)+‖v-z (Fin.last n)‖
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainFiniteHistory DerivativeChainContinuation
universe v
namespace DerivativeChainPhaseLock
noncomputable section

theorem prefix_root_lift {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hderiv : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (k : Fin (n+1)) :
    (row a (k.val+1)).eval (z k)=0 := by
  have hh := hz k
  simp only [row] at hh ⊢
  rw [show n+2-(k.val+1)=(n+1-(k.val+1))+1 by omega,
    Function.iterate_succ_apply,hderiv,iterate_derivative_C_mul,eval_mul,eval_C,hh,mul_zero]

end
end DerivativeChainPhaseLock

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
noncomputable section

theorem positive_square_distance_mean {ι : Type} [Fintype ι] (y : ι → ℂ) (x : ℂ) (p : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hV : 0<localSquareDistance y x p) : 0<localMeanDistance y x p := by
  have hD : 0 ≤ localMeanDistance y x p := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (norm_nonneg _))
  by_contra hnot
  have hz : localMeanDistance y x p=0 := le_antisymm (le_of_not_gt hnot) hD
  have he (i : ι) : p i*‖y i-x‖=0 := by
    have H := Finset.single_le_sum (s := (Finset.univ : Finset ι))
      (fun j _ => mul_nonneg (hp j) (norm_nonneg (y j-x))) (Finset.mem_univ i)
    change _ ≤ localMeanDistance y x p at H
    rw [hz] at H
    exact le_antisymm H (mul_nonneg (hp i) (norm_nonneg _))
  have hV0 : localSquareDistance y x p=0 := by
    unfold localSquareDistance
    apply Finset.sum_eq_zero
    intro i _
    rw [pow_two,← mul_assoc,he i,zero_mul]
  rw [hV0] at hV
  exact lt_irrefl 0 hV

theorem inverse_square_first_distance {ι : Type} [Fintype ι]
    (m p : ι → ℝ) (y : ι → ℂ) (x : ℂ) (S : ℝ)
    (hd : ∀ i,y i-x ≠ 0) (hw : ∀ i,p i=(m i/‖y i-x‖^2)/S) :
    localMeanDistance y x p=(∑ i,m i/‖y i-x‖)/S := by
  rw [localMeanDistance,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hw i,div_mul_eq_mul_div]
  congr 1
  field_simp [norm_ne_zero_iff.mpr (hd i)]

theorem root_probability_first_distance (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0) :
    localMeanDistance (fun w : P.roots.toFinset => (w:ℂ)) x (DerivativeChain.rootProbability P x)=
      (∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖)/inverseSquareSum P.roots x := by
  exact inverse_square_first_distance (fun w : P.roots.toFinset => (P.rootMultiplicity (w:ℂ):ℝ))
    (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x (inverseSquareSum P.roots x)
    (fun w => norm_pos_iff.mp (nonstationary_root_distance_pos P x hx (w:ℂ) (Multiset.mem_toFinset.mp w.property)))
    (root_probability_nonstationary P x hx)

theorem root_probability_local_reach_ratio (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hx : P.eval x ≠ 0) :
    0<localMeanDistance (fun w : P.roots.toFinset => (w:ℂ)) x (DerivativeChain.rootProbability P x) ∧
      0<(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖) ∧
      localSquareDistance (fun w : P.roots.toFinset => (w:ℂ)) x (DerivativeChain.rootProbability P x)/
        localMeanDistance (fun w : P.roots.toFinset => (w:ℂ)) x (DerivativeChain.rootProbability P x)=
          (P.natDegree:ℝ)/(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖) := by
  have hS := inverse_square_sum_positive P hP x hx
  have hN : 0<(P.natDegree:ℝ) := by exact_mod_cast (Polynomial.natDegree_pos_iff_degree_pos.mpr hP)
  have hV : localSquareDistance (fun w : P.roots.toFinset => (w:ℂ)) x (DerivativeChain.rootProbability P x)=
      (P.natDegree:ℝ)/inverseSquareSum P.roots x := root_inverse_square_radial_moment P hP x hx
  have hD := positive_square_distance_mean (fun w : P.roots.toFinset => (w:ℂ)) x
    (DerivativeChain.rootProbability P x) (DerivativeChain.rootProbability_nonneg P x) (by rw [hV]; positivity)
  have hfirst := root_probability_first_distance P x hx
  have hH : 0<(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖) := by
    rw [hfirst] at hD
    exact (div_pos_iff_of_pos_right hS).mp hD
  refine ⟨hD,hH,?_⟩
  rw [hV,hfirst]
  field_simp [hS.ne',hH.ne']

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_local_parent_history {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (j : (fromRoots a).roots.toFinset) :
    IsChain a (Fin.snoc z (j:ℂ)) := by
  have hP : 0<(fromRoots a).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    unfold fromRoots
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  intro k
  induction k using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_last,Fin.val_last,row,show n+2-(n+1+1)=0 by omega,
      Function.iterate_zero_apply] using DerivativeChain.rootProbability_support hP j
  | cast k =>
    simp only [Fin.snoc_castSucc,Fin.val_castSucc]
    exact prefix_root_lift a b hder z hz k

theorem actual_local_reach_extension {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (u : ℂ) (K : ℝ) (hK : 1<K)
    (hreach : 2*chainCost z ≤ (K-1)*localReach (fun j : (fromRoots a).roots.toFinset => (j:ℂ)) (z (Fin.last n))) :
    ∃ p : (fromRoots a).roots.toFinset → ℝ,
      BalancedWeights (fun j : (fromRoots a).roots.toFinset => (j:ℂ)) (z (Fin.last n)) p ∧
      Fintype.card {j : (fromRoots a).roots.toFinset // p j ≠ 0} ≤ 3 ∧
      (∀ j : (fromRoots a).roots.toFinset,IsChain a (Fin.snoc z (j:ℂ))) ∧
      (∑ j : (fromRoots a).roots.toFinset,p j*((chainCost (Fin.snoc z (j:ℂ)))^2-K*‖(j:ℂ)-u‖^2)) ≤
        (chainCost z)^2-K*‖z (Fin.last n)-u‖^2 := by
  classical
  let P := fromRoots a
  let x := z (Fin.last n)
  let y : P.roots.toFinset → ℂ := fun j => (j:ℂ)
  have hP : 0<P.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    unfold P fromRoots
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hP0 : P ≠ 0 := by
    intro hzero
    rw [hzero] at hP
    simp at hP
  have hcrit : P.derivative.eval x=0 := by
    have hb : (fromRoots b).eval x=0 := by
      simpa only [x,row,Fin.val_last,Nat.sub_self,Function.iterate_zero_apply] using hz (Fin.last n)
    change (fromRoots a).derivative.eval x=0
    rw [hder,eval_mul,eval_C,hb,mul_zero]
  by_cases hx : P.eval x=0
  · have hxroot : x ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hx)
    let jx : P.roots.toFinset := ⟨x,hxroot⟩
    let p : P.roots.toFinset → ℝ := fun j => if j=jx then 1 else 0
    have hp : BalancedWeights y x p := by
      refine ⟨fun j => by dsimp [p]; split_ifs <;> norm_num,?_,?_⟩
      · simp [p]
      · have hcast (j : P.roots.toFinset) : (p j:ℂ)=(if j=jx then 1 else 0) := by
          dsimp [p]
          split_ifs <;> norm_num
        simp_rw [hcast,ite_mul,one_mul,zero_mul]
        simp [y,jx]
    have hcard : Fintype.card {j : P.roots.toFinset // p j ≠ 0} ≤ 3 := by
      let f : {j : P.roots.toFinset // p j ≠ 0} → Fin 1 := fun _ => 0
      have hf : Function.Injective f := by
        intro i j _
        have hi : i.val=jx := by
          by_contra h
          exact i.property (by simp [p,h])
        have hj : j.val=jx := by
          by_contra h
          exact j.property (by simp [p,h])
        exact Subtype.ext (hi.trans hj.symm)
      exact (Fintype.card_le_of_injective f hf).trans (by norm_num)
    refine ⟨p,hp,hcard,actual_local_parent_history a b hder z hz,?_⟩
    simp [p,complex_chainCost_snoc,jx,x]
  · have hp0 : BalancedWeights y x (DerivativeChain.rootProbability P x) :=
      ⟨DerivativeChain.rootProbability_nonneg P x,DerivativeChain.sum_rootProbability hP x,
        by simpa only [y,Complex.real_smul] using DerivativeChain.rootProbability_mean hP hcrit⟩
    have hD := (root_probability_local_reach_ratio P hP x hx).1
    obtain ⟨p,hp,hmean,hcard,hmax⟩ := localReach_attained_three y x (DerivativeChain.rootProbability P x) hp0 hD
    have H : 2*chainCost z ≤ (K-1)*(localSquareDistance y x p/localMeanDistance y x p) := by
      rw [← hmax]
      exact hreach
    have hcost := local_cost_gap_of_ratio y x u p hp hmean (chainCost z) K H
    refine ⟨p,hp,hcard,actual_local_parent_history a b hder z hz,?_⟩
    simpa only [complex_chainCost_snoc,y,x] using hcost

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPhaseLock
open DerivativeChainPrefixLaws

theorem solution {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (u : ℂ) (K : ℝ) (hK : 1<K)
    (hreach : 2*chainCost z ≤ (K-1)*localReach (fun j : (fromRoots a).roots.toFinset => (j:ℂ)) (z (Fin.last n))) :
    ∃ p : (fromRoots a).roots.toFinset → ℝ,
      BalancedWeights (fun j : (fromRoots a).roots.toFinset => (j:ℂ)) (z (Fin.last n)) p ∧
      Fintype.card {j : (fromRoots a).roots.toFinset // p j ≠ 0} ≤ 3 ∧
      (∀ j : (fromRoots a).roots.toFinset,IsChain a (Fin.snoc z (j:ℂ))) ∧
      (∑ j : (fromRoots a).roots.toFinset,p j*((chainCost (Fin.snoc z (j:ℂ)))^2-K*‖(j:ℂ)-u‖^2)) ≤
        (chainCost z)^2-K*‖z (Fin.last n)-u‖^2 := by
  exact DerivativeChainPrefixLaws.actual_local_reach_extension a b hder z hz u K hK hreach
