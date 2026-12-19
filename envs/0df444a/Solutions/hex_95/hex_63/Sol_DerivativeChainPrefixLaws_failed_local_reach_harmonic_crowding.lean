-- Prove2me | solution 1 for DerivativeChainPrefixLaws.failed_local_reach_harmonic_crowding
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:13:58.626389+00:00
-- url     : https://prove2.me/submissions/47920de7-2895-4ea9-b7c4-2ee21c0f436c

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_33.hex_67.Thm_DerivativeChainPrefixLaws_bounded_fiber_concave_min_sparse
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainContinuation
end DerivativeChainContinuation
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

theorem localRatio_le_localReach {ι : Type} [Fintype ι] (y : ι → ℂ) (x : ℂ) (p : ι → ℝ)
    (hp : BalancedWeights y x p) (hD : 0<localMeanDistance y x p) :
    localSquareDistance y x p/localMeanDistance y x p ≤ localReach y x := by
  obtain ⟨q,hq,hDq,hcard,hmax⟩ := local_reach_sparse_max y x p hp hD
  have hb : BddAbove (localReachValues y x) := by
    refine ⟨localSquareDistance y x q/localMeanDistance y x q,?_⟩
    rintro t ⟨w,hw,hDw,rfl⟩
    exact hmax w hw hDw
  exact le_csSup hb ⟨p,hp,hD,rfl⟩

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

theorem root_harmonic_distance_multiset (P : ℂ[X]) (x : ℂ) :
    (∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖)=
      (P.roots.map (fun y => ‖y-x‖⁻¹)).sum := by
  rw [root_multiset_sum P (fun y => ‖y-x‖⁻¹)]
  simpa only [div_eq_mul_inv,nsmul_eq_mul] using (Finset.sum_coe_sort P.roots.toFinset (fun w : ℂ => (P.rootMultiplicity w:ℝ)*‖w-x‖⁻¹))

theorem root_inverse_ratio_le_localReach (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (P.natDegree:ℝ)/(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖) ≤
      localReach (fun w : P.roots.toFinset => (w:ℂ)) x := by
  have hp : BalancedWeights (fun w : P.roots.toFinset => (w:ℂ)) x (DerivativeChain.rootProbability P x) :=
    ⟨DerivativeChain.rootProbability_nonneg P x,DerivativeChain.sum_rootProbability hP x,
      by simpa only [Complex.real_smul] using DerivativeChain.rootProbability_mean hP hcrit⟩
  obtain ⟨hD,hH,hRatio⟩ := root_probability_local_reach_ratio P hP x hx
  rw [← hRatio]
  exact localRatio_le_localReach _ x _ hp hD

theorem failed_local_reach_harmonic_crowding (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) (A K : ℝ) (hK : 1<K)
    (hfail : ¬2*A ≤ (K-1)*localReach (fun w : P.roots.toFinset => (w:ℂ)) x) :
    0<A ∧ (K-1)*(P.natDegree:ℝ)<2*A*(P.roots.map (fun y => ‖y-x‖⁻¹)).sum ∧
      (K-1)*(P.natDegree:ℝ)/(2*A)<(P.roots.map (fun y => ‖y-x‖⁻¹)).sum := by
  have hH := (root_probability_local_reach_ratio P hP x hx).2.1
  have hN : 0<(P.natDegree:ℝ) := by exact_mod_cast (Polynomial.natDegree_pos_iff_degree_pos.mpr hP)
  have hlo := mul_le_mul_of_nonneg_left (root_inverse_ratio_le_localReach P hP x hcrit hx) (sub_nonneg.mpr hK.le)
  have hstrict : (K-1)*((P.natDegree:ℝ)/(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖))<2*A :=
    hlo.trans_lt (lt_of_not_ge hfail)
  have hleftpos : 0<(K-1)*((P.natDegree:ℝ)/(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖)) :=
    mul_pos (sub_pos.mpr hK) (div_pos hN hH)
  have hA : 0<A := by linarith
  have hcross : (K-1)*(P.natDegree:ℝ)<2*A*(∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖) := by
    exact (div_lt_iff₀ hH).mp (by simpa only [mul_div_assoc] using hstrict)
  rw [root_harmonic_distance_multiset] at hcross
  exact ⟨hA,hcross,(div_lt_iff₀ (mul_pos (by norm_num) hA)).2 (by nlinarith [hcross])⟩

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
open DerivativeChainPrefixLaws

theorem solution (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) (A K : ℝ) (hK : 1<K)
    (hfail : ¬2*A ≤ (K-1)*localReach (fun w : P.roots.toFinset => (w:ℂ)) x) :
    0<A ∧ (K-1)*(P.natDegree:ℝ)<2*A*(P.roots.map (fun y => ‖y-x‖⁻¹)).sum ∧
      (K-1)*(P.natDegree:ℝ)/(2*A)<(P.roots.map (fun y => ‖y-x‖⁻¹)).sum := by
  exact DerivativeChainPrefixLaws.failed_local_reach_harmonic_crowding P hP x hcrit hx A K hK hfail
