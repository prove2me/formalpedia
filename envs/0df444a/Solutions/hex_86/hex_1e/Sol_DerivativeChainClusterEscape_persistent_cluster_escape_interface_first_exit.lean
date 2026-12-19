-- Prove2me | solution 1 for DerivativeChainClusterEscape.persistent_cluster_escape_interface_first_exit
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:48:39.181478+00:00
-- url     : https://prove2.me/submissions/3bde9843-5d16-4c7a-a160-a81ebfa16371

import Mathlib
import Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainContinuation
end DerivativeChainContinuation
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
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem root_multiset_sum {M : Type} [AddCommMonoid M] (P : ℂ[X]) (f : ℂ → M) :
    (P.roots.map f).sum = ∑ w ∈ P.roots.toFinset, P.rootMultiplicity w • f w := by
  simpa only [Polynomial.count_roots] using Finset.sum_multiset_map_count P.roots f

theorem multiset_filtered_sum {M : Type} [AddCommMonoid M] (s : Multiset ℂ)
    (f : ℂ → M) (A : ℂ → Prop) [DecidablePred A] :
    ((s.filter A).map f).sum=(s.map (fun w => if A w then f w else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : A a <;> simp [ha,ih]

theorem root_multiset_filtered_sum {M : Type} [AddCommMonoid M] (P : ℂ[X])
    (f : ℂ → M) (A : ℂ → Prop) [DecidablePred A] :
    ((P.roots.filter A).map f).sum =
      ∑ w : P.roots.toFinset, if A (w:ℂ) then P.rootMultiplicity (w:ℂ) • f (w:ℂ) else 0 := by
  rw [multiset_filtered_sum,root_multiset_sum]
  simp only [smul_ite,smul_zero]
  exact (Finset.sum_coe_sort P.roots.toFinset
    (fun w : ℂ => if A w then P.rootMultiplicity w • f w else 0)).symm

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

theorem root_probability_stationary (P : ℂ[X]) (hP : P ≠ 0) (x : ℂ)
    (hx : P.eval x=0) (w : P.roots.toFinset) :
    DerivativeChain.rootProbability P x w = if (w:ℂ)=x then 1 else 0 := by
  have hmem : x ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hx)
  simp [DerivativeChain.rootProbability,Polynomial.derivRootWeight,hx,Pi.single_apply,
    Function.update_apply,hmem,eq_comm]

theorem nonstationary_root_distance_pos (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : ℂ) (hw : w ∈ P.roots) : 0 < ‖w-x‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hwe : w=x := sub_eq_zero.mp he
  have hroot := (Polynomial.mem_roots'.mp hw).2
  rw [hwe] at hroot
  exact hx hroot

noncomputable def outerMass (P : ℂ[X]) (x c : ℂ) (ε : ℝ) : ℝ :=
  ∑ w : P.roots.toFinset, if ε < ‖(w:ℂ)-c‖ then DerivativeChain.rootProbability P x w else 0

theorem outerMass_nonstationary (P : ℂ[X]) (x c : ℂ) (ε : ℝ) (hx : P.eval x ≠ 0) :
    outerMass P x c ε =
      inverseSquareSum (P.roots.filter (fun w => ε < ‖w-c‖)) x / inverseSquareSum P.roots x := by
  rw [outerMass,inverseSquareSum,root_multiset_filtered_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [root_probability_nonstationary P x hx,nsmul_eq_mul,div_eq_mul_inv]

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem inverseSquareSum_nonneg (s : Multiset ℂ) (x : ℂ) : 0 ≤ inverseSquareSum s x := by
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ha
  positivity

theorem inverseSquareSum_filter_le (s : Multiset ℂ) (x : ℂ) (A : ℂ → Prop) [DecidablePred A] :
    inverseSquareSum (s.filter A) x ≤ inverseSquareSum s x := by
  rw [inverseSquareSum,multiset_filtered_sum,inverseSquareSum]
  apply Multiset.sum_map_le_sum_map
  intro w _
  split_ifs
  · rfl
  · positivity

theorem positive_inner_degree (P : ℂ[X]) (c : ℂ) (ε : ℝ)
    (hk : 0 < (innerRoots P c ε).card) : 0 < P.degree := by
  have hcard : (innerRoots P c ε).card ≤ P.roots.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  apply Polynomial.natDegree_pos_iff_degree_pos.mp
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
  exact hk.trans_le hcard

theorem inner_inverse_square_lower (P : ℂ[X]) (x c : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hx : ‖x-c‖ ≤ ε) (hnonstat : P.eval x ≠ 0) :
    ((innerRoots P c ε).card:ℝ) ≤ 4*ε^2*inverseSquareSum (innerRoots P c ε) x := by
  have hpoint (w : ℂ) (hw : w ∈ innerRoots P c ε) :
      (1:ℝ) ≤ 4*ε^2*(‖w-x‖^2)⁻¹ := by
    have hm := Multiset.mem_filter.mp hw
    have hd : 0 < ‖w-x‖ := nonstationary_root_distance_pos P x hnonstat w hm.1
    have ht : ‖w-x‖ ≤ 2*ε := by
      have hh : ‖w-x‖ ≤ ‖w-c‖+‖c-x‖ := by simpa only [dist_eq_norm] using dist_triangle w c x
      rw [norm_sub_rev c x] at hh
      linarith [hm.2]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    have hs := pow_le_pow_left₀ (norm_nonneg (w-x)) ht 2
    nlinarith
  have hs := Multiset.sum_map_le_sum_map (s := innerRoots P c ε) (fun _ => (1:ℝ))
    (fun w => 4*ε^2*(‖w-x‖^2)⁻¹) hpoint
  simpa [inverseSquareSum,Multiset.sum_map_mul_left,nsmul_eq_mul] using hs

theorem outer_inverse_square_upper (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hgap : ε < G) (hx : ‖x-c‖ ≤ ε) (hsep : SeparatedRoots P c ε G) :
    inverseSquareSum (outerRoots P c ε) x ≤ ((outerRoots P c ε).card:ℝ)/(G-ε)^2 := by
  have hΔ : 0 < G-ε := by linarith
  have hpoint (w : ℂ) (hw : w ∈ outerRoots P c ε) :
      (‖w-x‖^2)⁻¹ ≤ 1/(G-ε)^2 := by
    have hm := Multiset.mem_filter.mp hw
    have hG := hsep w hm.1 hm.2
    have ht : ‖w-c‖ ≤ ‖w-x‖+‖x-c‖ := by simpa only [dist_eq_norm] using dist_triangle w x c
    have hd : G-ε ≤ ‖w-x‖ := by linarith
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hΔ)
      (pow_le_pow_left₀ hΔ.le hd 2)
  have hs := Multiset.sum_map_le_sum_map (s := outerRoots P c ε)
    (fun w => (‖w-x‖^2)⁻¹) (fun _ => 1/(G-ε)^2) hpoint
  simpa [inverseSquareSum,nsmul_eq_mul,div_eq_mul_inv] using hs

theorem outerMass_stationary_zero (P : ℂ[X]) (hP : P ≠ 0) (x c : ℂ) (ε : ℝ)
    (hx : ‖x-c‖ ≤ ε) (hroot : P.eval x=0) : outerMass P x c ε=0 := by
  rw [outerMass]
  apply Finset.sum_eq_zero
  intro w _
  by_cases ho : ε < ‖(w:ℂ)-c‖
  · rw [if_pos ho,root_probability_stationary P hP x hroot w]
    have hne : (w:ℂ) ≠ x := by intro he; rw [he] at ho; linarith
    rw [if_neg hne]
  · rw [if_neg ho]

theorem separated_outer_mass_bound (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hε : 0 ≤ ε) (hgap : ε < G) (hx : ‖x-c‖ ≤ ε)
    (hsep : SeparatedRoots P c ε G) (hk : 0 < (innerRoots P c ε).card) :
    outerMass P x c ε ≤ 4*((outerRoots P c ε).card:ℝ)*ε^2/
      (((innerRoots P c ε).card:ℝ)*(G-ε)^2) := by
  have hP := positive_inner_degree P c ε hk
  have hkR : (0:ℝ) < (innerRoots P c ε).card := by exact_mod_cast hk
  have hΔ : 0 < G-ε := by linarith
  by_cases hroot : P.eval x=0
  · have hP0 : P ≠ 0 := by intro he; simp [he] at hP
    rw [outerMass_stationary_zero P hP0 x c ε hx hroot]
    positivity
  · have hS := inverse_square_sum_positive P hP x hroot
    have hinner := inner_inverse_square_lower P x c ε hε hx hroot
    have hle := inverseSquareSum_filter_le P.roots x (fun w => ‖w-c‖ ≤ ε)
    have htotal : ((innerRoots P c ε).card:ℝ) ≤ 4*ε^2*inverseSquareSum P.roots x :=
      hinner.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have houter := outer_inverse_square_upper P x c ε G hgap hx hsep
    have hcross := (le_div_iff₀ (sq_pos_of_pos hΔ)).mp houter
    rw [outerMass_nonstationary P x c ε hroot]
    change inverseSquareSum (outerRoots P c ε) x / inverseSquareSum P.roots x ≤ _
    apply (div_le_div_iff₀ hS (mul_pos hkR (sq_pos_of_pos hΔ))).mpr
    have h1 := mul_le_mul_of_nonneg_left hcross hkR.le
    have h2 := mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg (outerRoots P c ε).card)
    nlinarith only [h1,h2]

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem traceMass_nonneg (P : ℕ → ℂ[X]) (x : ℂ) (n : ℕ) (i : RootTraces P n) :
    0 ≤ traceMass P x n i := by
  induction n with
  | zero => norm_num [traceMass]
  | succ n ih => exact mul_nonneg (ih i.1) (DerivativeChain.rootProbability_nonneg _ _ _)

theorem traceMass_total (P : ℕ → ℂ[X]) (x : ℂ) (n : ℕ)
    (hdegree : ∀ j<n, 0 < (P (j+1)).degree) :
    (∑ i : RootTraces P n, traceMass P x n i)=1 := by
  induction n with
  | zero => simp [RootTraces,traceMass]
  | succ n ih =>
    change (∑ ij : RootTraces P n × (P (n+1)).roots.toFinset,
      traceMass P x n ij.1*DerivativeChain.rootProbability (P (n+1))
        (tracePath P x n ij.1 (Fin.last n)) ij.2)=1
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,DerivativeChain.sum_rootProbability (hdegree n (by omega)),mul_one]
    exact ih (fun j hj => hdegree j (by omega))

theorem tracePath_actual (P : ℕ → ℂ[X]) (x : ℂ) (hx : x ∈ (P 0).roots)
    (n : ℕ) (i : RootTraces P n) : ∀ j, tracePath P x n i j ∈ (P j.val).roots := by
  induction n with
  | zero => intro j; simpa only [tracePath,show j.val=0 by omega] using hx
  | succ n ih =>
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [tracePath,Fin.snoc_last,Fin.val_last] using Multiset.mem_toFinset.mp i.2.property
    | cast j => simpa only [tracePath,Fin.snoc_castSucc,Fin.val_castSucc] using ih i.1 j

theorem traceEscaped_iff (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ) (i : RootTraces P n) :
    traceEscaped P x c ε n i ↔ ∃ j, ε < ‖tracePath P x n i j-c‖ := by
  induction n with
  | zero => simp [traceEscaped,tracePath]
  | succ n ih =>
    constructor
    · intro h
      rcases h with h|h
      · obtain ⟨j,hj⟩ := (ih i.1).mp h
        exact ⟨j.castSucc,by simpa only [tracePath,Fin.snoc_castSucc] using hj⟩
      · exact ⟨Fin.last (n+1),by simpa only [tracePath,Fin.snoc_last] using h⟩
    · rintro ⟨j,hj⟩
      induction j using Fin.lastCases with
      | last => exact Or.inr (by simpa only [tracePath,Fin.snoc_last] using hj)
      | cast j => exact Or.inl ((ih i.1).mpr ⟨j,by simpa only [tracePath,Fin.snoc_castSucc] using hj⟩)

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem trace_endpoint_inside (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (i : RootTraces P n) (hi : ¬traceEscaped P x c ε n i) :
    ‖tracePath P x n i (Fin.last n)-c‖ ≤ ε := by
  by_contra h
  exact hi ((traceEscaped_iff P x c ε n i).mpr ⟨Fin.last n,lt_of_not_ge h⟩)

theorem escape_probability_succ (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hdegree : 0 < (P (n+1)).degree) :
    escapeProbability P x c ε (n+1) = escapeProbability P x c ε n +
      ∑ i : RootTraces P n, traceMass P x n i *
        (if traceEscaped P x c ε n i then 0 else
          outerMass (P (n+1)) (tracePath P x n i (Fin.last n)) c ε) := by
  rw [escapeProbability,escapeProbability,← Finset.sum_add_distrib]
  simp only [RootTraces,Fintype.sum_prod_type,traceMass,traceEscaped]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : traceEscaped P x c ε n i
  · simp only [hi,true_or,ite_true,mul_one,mul_zero,add_zero,← Finset.mul_sum,
      DerivativeChain.sum_rootProbability hdegree]
  · simp only [hi,false_or,ite_false,mul_zero,zero_add,outerMass]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp

theorem escape_probability_step_bound (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hdegree : ∀ j<n+1, 0 < (P (j+1)).degree) (β : ℝ) (hβ : 0 ≤ β)
    (hlocal : ∀ i : RootTraces P n, ¬traceEscaped P x c ε n i →
      outerMass (P (n+1)) (tracePath P x n i (Fin.last n)) c ε ≤ β) :
    escapeProbability P x c ε (n+1) ≤ escapeProbability P x c ε n+β := by
  rw [escape_probability_succ P x c ε n (hdegree n (by omega))]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ i : RootTraces P n, traceMass P x n i * β := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (traceMass_nonneg P x n i)
      split_ifs with hi
      · exact hβ
      · exact hlocal i hi
    _ = β := by rw [← Finset.sum_mul,traceMass_total P x n (fun j hj => hdegree j (by omega)),one_mul]

theorem escape_probability_sum_bound (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hx : ‖x-c‖ ≤ ε) (hdegree : ∀ j<n, 0 < (P (j+1)).degree)
    (β : ℕ → ℝ) (hβ : ∀ j<n, 0 ≤ β j)
    (hlocal : ∀ j<n, ∀ i : RootTraces P j, ¬traceEscaped P x c ε j i →
      outerMass (P (j+1)) (tracePath P x j i (Fin.last j)) c ε ≤ β j) :
    escapeProbability P x c ε n ≤ ∑ j ∈ Finset.range n, β j := by
  induction n with
  | zero => simp [escapeProbability,traceEscaped,not_lt_of_ge hx]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (escape_probability_step_bound P x c ε n hdegree (β n) (hβ n (by omega))
      (hlocal n (by omega))).trans (add_le_add
        (ih (fun j hj => hdegree j (by omega)) (fun j hj => hβ j (by omega))
          (fun j hj => hlocal j (by omega))) le_rfl)

theorem first_exit_edge_cost_bound (P : ℕ → ℂ[X]) (x c o : ℂ) (ε R : ℝ)
    (hR : 0 ≤ R) (hx : x ∈ (P 0).roots) (n : ℕ)
    (hdisk : ∀ j≤n, ∀ w ∈ (P j).roots, ‖w-o‖ ≤ R) (i : RootTraces P n) :
    firstExitEdgeCost P x c ε n i ≤ 2*R*(if traceEscaped P x c ε n i then 1 else 0) := by
  induction n with
  | zero => simp only [firstExitEdgeCost]; positivity
  | succ n ih =>
    have hold := ih (fun j hj => hdisk j (by omega)) i.1
    have hedge : ‖(i.2:ℂ)-tracePath P x n i.1 (Fin.last n)‖ ≤ 2*R := by
      have ha := hdisk (n+1) (by omega) (i.2:ℂ) (Multiset.mem_toFinset.mp i.2.property)
      have hb := hdisk n (by omega) _ (tracePath_actual P x hx n i.1 (Fin.last n))
      have ht : ‖(i.2:ℂ)-tracePath P x n i.1 (Fin.last n)‖ ≤
          ‖(i.2:ℂ)-o‖+‖o-tracePath P x n i.1 (Fin.last n)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (i.2:ℂ) o (tracePath P x n i.1 (Fin.last n))
      rw [norm_sub_rev o] at ht
      linarith
    by_cases hi : traceEscaped P x c ε n i.1 <;>
      by_cases hw : ε < ‖(i.2:ℂ)-c‖ <;>
      simp only [firstExitEdgeCost,traceEscaped,hi,hw,not_true_eq_false,not_false_eq_true,
        false_and,true_and,true_or,false_or,ite_true,ite_false,add_zero,mul_zero,mul_one] at * <;> linarith

theorem expected_first_exit_edge_cost_bound (P : ℕ → ℂ[X]) (x c o : ℂ) (ε R : ℝ)
    (hR : 0 ≤ R) (hx : x ∈ (P 0).roots) (n : ℕ)
    (hdisk : ∀ j≤n, ∀ w ∈ (P j).roots, ‖w-o‖ ≤ R) :
    expectedFirstExitEdgeCost P x c ε n ≤ 2*R*escapeProbability P x c ε n := by
  rw [expectedFirstExitEdgeCost,escapeProbability,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (first_exit_edge_cost_bound P x c o ε R hR hx n hdisk i)
    (traceMass_nonneg P x n i)
  simpa only [mul_left_comm,mul_assoc] using h

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
open scoped BigOperators
namespace DerivativeChainClusterEscape

theorem cluster_harmonic_index_sum (k J : ℕ) (hJ : J ≤ k) :
    (∑ j ∈ Finset.range J, (((k-J+j+1:ℕ):ℝ))⁻¹)=clusterHarmonic k J := by
  have hs : Finset.Icc (k-J+1) k=Finset.Ico (k-J+1) (k+1) := by
    ext q
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [clusterHarmonic,hs,Finset.sum_Ico_eq_sum_range,show k+1-(k-J+1)=J by omega]
  apply Finset.sum_congr rfl
  intro j _
  rw [show k-J+1+j=k-J+j+1 by omega]

end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem outward_row_derivative (p : ℂ[X]) (J j : ℕ) (hj : j<J) :
    (outwardRow p J (j+1)).derivative=outwardRow p J j := by
  unfold outwardRow
  rw [show J-j=(J-(j+1))+1 by omega,Function.iterate_succ_apply']

theorem persistent_parent_data (p : ℂ[X]) (c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hJ : J≤k) (hpersist : PersistentCluster p c ε G k r J) (j : ℕ) (hj : j<J) :
    (innerRoots (outwardRow p J (j+1)) c ε).card=k-J+j+1 ∧
      (outerRoots (outwardRow p J (j+1)) c ε).card=r ∧
      SeparatedRoots (outwardRow p J (j+1)) c ε G ∧
      0<(outwardRow p J (j+1)).degree := by
  obtain ⟨hinner,houter,hsep⟩ := hpersist (J-(j+1)) (by omega)
  have hi : (innerRoots (outwardRow p J (j+1)) c ε).card=k-J+j+1 := by
    simpa only [outwardRow,show k-(J-(j+1))=k-J+j+1 by omega] using hinner
  exact ⟨hi,houter,hsep,positive_inner_degree _ c ε (by rw [hi]; omega)⟩

theorem persistent_cluster_escape (p : ℂ[X]) (x c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hε : 0≤ε) (hgap : ε<G) (hJ : J≤k) (hx : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) :
    escapeProbability (outwardRow p J) x c ε J ≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J := by
  let A : ℝ := 4*(r:ℝ)*ε^2/(G-ε)^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hb := escape_probability_sum_bound (outwardRow p J) x c ε J hx
    (fun j hj => (persistent_parent_data p c ε G k r J hJ hpersist j hj).2.2.2)
    (fun j => A*(((k-J+j+1:ℕ):ℝ))⁻¹)
    (fun j _ => mul_nonneg hA (by positivity)) (by
      intro j hj i hi
      obtain ⟨hinner,houter,hsep,_⟩ := persistent_parent_data p c ε G k r J hJ hpersist j hj
      have hbound := separated_outer_mass_bound (outwardRow p J (j+1))
        (tracePath (outwardRow p J) x j i (Fin.last j)) c ε G hε hgap
        (trace_endpoint_inside _ x c ε j i hi) hsep (by rw [hinner]; omega)
      rw [hinner,houter] at hbound
      convert hbound using 1 <;> dsimp [A] <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)
  simpa only [← Finset.mul_sum,cluster_harmonic_index_sum k J hJ] using hb

theorem persistent_cluster_first_exit (p : ℂ[X]) (x c o : ℂ) (ε G R : ℝ) (k r J : ℕ)
    (hε : 0≤ε) (hgap : ε<G) (hR : 0≤R) (hJ : J≤k)
    (hx : x∈((Polynomial.derivative^[J]) p).roots) (hxin : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J)
    (hdisk : ∀ d≤J, ∀ w∈((Polynomial.derivative^[d]) p).roots, ‖w-o‖≤R) :
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J ≤
      2*R*escapeProbability (outwardRow p J) x c ε J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J ≤
      2*R*((4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J) := by
  have hstart : x∈(outwardRow p J 0).roots := by simpa only [outwardRow,Nat.sub_zero] using hx
  have he := expected_first_exit_edge_cost_bound (outwardRow p J) x c o ε R hR hstart J
    (fun j _ => hdisk (J-j) (by omega))
  exact ⟨he,he.trans (mul_le_mul_of_nonneg_left
    (persistent_cluster_escape p x c ε G k r J hε hgap hJ hxin hpersist) (by positivity))⟩

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open scoped BigOperators

theorem finite_norm_mean_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) :
    ‖∑ i, (w i : ℂ)*z i‖ ≤ ∑ i, w i*‖z i‖ := by
  calc
    _ ≤ ∑ i, ‖(w i : ℂ)*z i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]

theorem finite_distance_mean_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) (b x : ℂ)
    (hm : ∑ i, (w i : ℂ)*z i=b) :
    ‖x-b‖ ≤ ∑ i, w i*‖x-z i‖ := by
  have he : (∑ i, (w i:ℂ)*(x-z i))=x-b := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs, hm]
    simp
  simpa only [he] using finite_norm_mean_le w (fun i => x-z i) hw

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem critical_root_in_source_disk (P : ℂ[X]) (hP : 0<P.degree) (o x : ℂ) (R : ℝ)
    (hdisk : ∀ w∈P.roots, ‖w-o‖≤R) (hcrit : P.derivative.eval x=0) : ‖x-o‖≤R := by
  have hm : (∑ w : P.roots.toFinset, (DerivativeChain.rootProbability P x w:ℂ)*(w:ℂ))=x := by
    simpa only [Complex.real_smul] using DerivativeChain.rootProbability_mean hP hcrit
  have hb := DerivativeChainContinuation.finite_distance_mean_le
    (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ))
    (DerivativeChain.rootProbability_nonneg P x) (DerivativeChain.sum_rootProbability hP x) x o hm
  rw [norm_sub_rev o x] at hb
  apply hb.trans
  calc
    _ ≤ ∑ w : P.roots.toFinset, DerivativeChain.rootProbability P x w*R := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (DerivativeChain.rootProbability_nonneg P x w)
      simpa only [norm_sub_rev o (w:ℂ)] using hdisk (w:ℂ) (Multiset.mem_toFinset.mp w.property)
    _ = R := by rw [← Finset.sum_mul,DerivativeChain.sum_rootProbability hP x,one_mul]

theorem persistent_derivative_source_disk (p : ℂ[X]) (c o : ℂ) (ε G R : ℝ) (k r J : ℕ)
    (hJ : J≤k) (hpersist : PersistentCluster p c ε G k r J)
    (hdisk : ∀ w∈p.roots, ‖w-o‖≤R) :
    ∀ d≤J, ∀ w∈((Polynomial.derivative^[d]) p).roots, ‖w-o‖≤R := by
  intro d
  induction d with
  | zero => simpa only [Function.iterate_zero_apply] using (fun _ : 0≤J => hdisk)
  | succ d ih =>
    intro hd w hw
    have hinner := (hpersist d (by omega)).1
    have hdegree : 0<((Polynomial.derivative^[d]) p).degree := by
      apply positive_inner_degree _ c ε
      rw [hinner]
      omega
    apply critical_root_in_source_disk _ hdegree o w R (ih (by omega))
    have hroot := (Polynomial.mem_roots'.mp hw).2
    simpa only [Function.iterate_succ_apply',Polynomial.IsRoot] using hroot

theorem persistent_cluster_first_exit_source_disk (p : ℂ[X]) (x c o : ℂ)
    (ε G R : ℝ) (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hR : 0≤R) (hJ : J≤k)
    (hx : x∈((Polynomial.derivative^[J]) p).roots) (hxin : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (hdisk : ∀ w∈p.roots, ‖w-o‖≤R) :
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J ≤
      2*R*escapeProbability (outwardRow p J) x c ε J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J ≤
      2*R*((4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J) :=
  persistent_cluster_first_exit p x c o ε G R k r J hε hgap hR hJ hx hxin hpersist
    (persistent_derivative_source_disk p c o ε G R k r J hJ hpersist hdisk)

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem root_probability_increment_mean (P : ℂ[X]) (hP : 0 < P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) :
    (∑ w : P.roots.toFinset, DerivativeChain.rootProbability P x w • ((w:ℂ)-x))=0 := by
  have hmean := DerivativeChain.rootProbability_mean hP hcrit
  have hsum := DerivativeChain.sum_rootProbability hP x
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hmean,hsum,one_smul,sub_self]

theorem deriv_weight_increment_balance (P : ℂ[X]) (hP : 0 < P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) :
    (∑ w : P.roots.toFinset, P.derivRootWeight x (w:ℂ) • ((w:ℂ)-x))=0 := by
  let S : ℝ := ∑ w ∈ P.roots.toFinset, P.derivRootWeight x w
  have hS : 0 < S := Polynomial.sum_derivRootWeight_pos hP x
  have hpoint (w : P.roots.toFinset) : S*DerivativeChain.rootProbability P x w=P.derivRootWeight x (w:ℂ) := by
    rw [DerivativeChain.rootProbability]
    change S*(P.derivRootWeight x (w:ℂ)/S)=_
    field_simp
  calc
    _ = S • (∑ w : P.roots.toFinset, DerivativeChain.rootProbability P x w • ((w:ℂ)-x)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [smul_smul,hpoint]
    _ = 0 := by rw [root_probability_increment_mean P hP x hcrit,smul_zero]

theorem inverse_square_increment_balance (P : ℂ[X]) (hP : 0 < P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (P.roots.map (fun w => (‖w-x‖^2)⁻¹ • (w-x))).sum=0 := by
  calc
    _ = ∑ w : P.roots.toFinset, P.derivRootWeight x (w:ℂ) • ((w:ℂ)-x) := by
      rw [root_multiset_sum,Finset.sum_coe_sort P.roots.toFinset
        (fun w : ℂ => P.derivRootWeight x w • (w-x))]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Complex.real_smul,nsmul_eq_mul,Polynomial.derivRootWeight,if_neg hx,
        div_eq_mul_inv,norm_sub_rev x w,Complex.ofReal_mul,Complex.ofReal_natCast]
      ring
    _ = 0 := deriv_weight_increment_balance P hP x hcrit

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

def multisetCenter (s : Multiset ℂ) (f : ℂ → ℝ) : ℂ :=
  s.toFinset.centerMass (fun w => (s.count w:ℝ)*f w) id

theorem multiset_weight_sum (s : Multiset ℂ) (f : ℂ → ℝ) :
    (∑ w ∈ s.toFinset, (s.count w:ℝ)*f w)=(s.map f).sum := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]

theorem multiset_weight_moment (s : Multiset ℂ) (f : ℂ → ℝ) (z : ℂ → ℂ) :
    (∑ w ∈ s.toFinset, ((s.count w:ℝ)*f w) • z w)=(s.map (fun w => f w • z w)).sum := by
  rw [Finset.sum_multiset_map_count]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Complex.real_smul,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem multiset_center_mem (s : Multiset ℂ) (f : ℂ → ℝ)
    (hf : ∀ w∈s, 0 ≤ f w) (hS : 0 < (s.map f).sum) :
    multisetCenter s f ∈ convexHull ℝ (s.toFinset : Set ℂ) := by
  apply Finset.centerMass_id_mem_convexHull
  · intro w hw
    exact mul_nonneg (Nat.cast_nonneg _) (hf w (Multiset.mem_toFinset.mp hw))
  · rwa [multiset_weight_sum]

theorem multiset_center_increment (s : Multiset ℂ) (f : ℂ → ℝ) (x : ℂ)
    (hS : (s.map f).sum ≠ 0) :
    multisetCenter s f-x = (s.map f).sum⁻¹ • (s.map (fun w => f w • (w-x))).sum := by
  unfold multisetCenter Finset.centerMass
  rw [multiset_weight_sum,multiset_weight_moment]
  have hm : (s.map (fun w => f w • x)).sum=(s.map f).sum • x := by
    clear hS
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih => simpa only [Multiset.map_cons,Multiset.sum_cons,add_smul] using congrArg (f w • x + ·) ih
  have hs : (s.map (fun w => f w • (w-x))).sum =
      (s.map (fun w => f w • w)).sum-(s.map f).sum • x := by
    simp only [smul_sub,Multiset.sum_map_sub,hm]
  rw [hs,smul_sub,smul_smul,inv_mul_cancel₀ hS,one_smul]
  rfl

theorem inner_outer_increment_balance (P : ℂ[X]) (hP : 0 < P.degree) (x c : ℂ) (ε : ℝ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x≠0) :
    ((innerRoots P c ε).map (fun w => (‖w-x‖^2)⁻¹ • (w-x))).sum =
      -((outerRoots P c ε).map (fun w => (‖w-x‖^2)⁻¹ • (w-x))).sum := by
  have hsplit : innerRoots P c ε + outerRoots P c ε=P.roots := by
    simpa only [innerRoots,outerRoots,not_le] using
      Multiset.filter_add_not (fun w : ℂ => ‖w-c‖ ≤ ε) P.roots
  have hb := inverse_square_increment_balance P hP x hcrit hx
  rw [← hsplit,Multiset.map_add,Multiset.sum_add] at hb
  exact eq_neg_of_add_eq_zero_left hb

theorem outer_increment_norm_bound (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hgap : ε<G) (hx : ‖x-c‖≤ε) (hsep : SeparatedRoots P c ε G) :
    ‖((outerRoots P c ε).map (fun w => (‖w-x‖^2)⁻¹ • (w-x))).sum‖ ≤
      ((outerRoots P c ε).card:ℝ)/(G-ε) := by
  have hΔ : 0<G-ε := by linarith
  calc
    _ ≤ ((outerRoots P c ε).map (fun w => ‖(‖w-x‖^2)⁻¹ • (w-x)‖)).sum := by
      simpa only [Multiset.map_map,Function.comp_def] using norm_multiset_sum_le
        ((outerRoots P c ε).map (fun w => (‖w-x‖^2)⁻¹ • (w-x)))
    _ ≤ ((outerRoots P c ε).map (fun _ => 1/(G-ε))).sum := by
      apply Multiset.sum_map_le_sum_map
      intro w hw
      have hm := Multiset.mem_filter.mp hw
      have hG := hsep w hm.1 hm.2
      have ht : ‖w-c‖ ≤ ‖w-x‖+‖x-c‖ := by simpa only [dist_eq_norm] using dist_triangle w x c
      have hd : G-ε≤‖w-x‖ := by linarith
      have hp : 0<‖w-x‖ := hΔ.trans_le hd
      have heq : ‖(‖w-x‖^2)⁻¹ • (w-x)‖=1/‖w-x‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        field_simp
      rw [heq]
      exact one_div_le_one_div_of_le hΔ hd
    _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

theorem separated_cluster_interface (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hε : 0≤ε) (hgap : ε<G) (hx : ‖x-c‖≤ε) (hcrit : P.derivative.eval x=0)
    (hsep : SeparatedRoots P c ε G) (hk : 0<(innerRoots P c ε).card) :
    ∃ y∈convexHull ℝ ((innerRoots P c ε).toFinset : Set ℂ),
      ‖x-y‖ ≤ 4*((outerRoots P c ε).card:ℝ)*ε^2/
        (((innerRoots P c ε).card:ℝ)*(G-ε)) := by
  have hP := positive_inner_degree P c ε hk
  have hP0 : P≠0 := by intro he; simp [he] at hP
  have hkR : (0:ℝ)<(innerRoots P c ε).card := by exact_mod_cast hk
  have hΔ : 0<G-ε := by linarith
  by_cases hroot : P.eval x=0
  · refine ⟨x,subset_convexHull ℝ _ ?_,?_⟩
    · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨Polynomial.mem_roots'.mpr ⟨hP0,hroot⟩,hx⟩)
    · simp only [sub_self,norm_zero]
      positivity
  · let f : ℂ→ℝ := fun w => (‖w-x‖^2)⁻¹
    let s := innerRoots P c ε
    have hinner := inner_inverse_square_lower P x c ε hε hx hroot
    have hS : 0<(s.map f).sum := by
      have hn := inverseSquareSum_nonneg s x
      change 0 < inverseSquareSum s x
      by_contra h
      have hz : inverseSquareSum s x=0 := le_antisymm (le_of_not_gt h) hn
      change ((innerRoots P c ε).card:ℝ)≤4*ε^2*inverseSquareSum s x at hinner
      rw [hz,mul_zero] at hinner
      linarith
    have hinv : ((s.map f).sum)⁻¹≤4*ε^2/((s.card:ℕ):ℝ) := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hS hkR).mpr
      simpa only [one_mul,s,f,inverseSquareSum] using hinner
    have hbal := inner_outer_increment_balance P hP x c ε hcrit hroot
    have hnorm := outer_increment_norm_bound P x c ε G hgap hx hsep
    refine ⟨multisetCenter s f,multiset_center_mem s f (by intros; dsimp [f]; positivity) hS,?_⟩
    rw [norm_sub_rev x,multiset_center_increment s f x hS.ne',norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hS.le)]
    change (s.map f).sum⁻¹ * ‖((innerRoots P c ε).map
      (fun w => (‖w-x‖^2)⁻¹ • (w-x))).sum‖≤_
    rw [hbal,norm_neg]
    calc
      _ ≤ (s.map f).sum⁻¹ * (((outerRoots P c ε).card:ℝ)/(G-ε)) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hS.le)
      _ ≤ (4*ε^2/((s.card:ℕ):ℝ))*(((outerRoots P c ε).card:ℝ)/(G-ε)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = _ := by rw [div_mul_div_comm]; dsimp [s]; ring

theorem separated_cluster_interface_infDist (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hε : 0≤ε) (hgap : ε<G) (hx : ‖x-c‖≤ε) (hcrit : P.derivative.eval x=0)
    (hsep : SeparatedRoots P c ε G) (hk : 0<(innerRoots P c ε).card) :
    Metric.infDist x (convexHull ℝ ((innerRoots P c ε).toFinset : Set ℂ)) ≤
      4*((outerRoots P c ε).card:ℝ)*ε^2/(((innerRoots P c ε).card:ℝ)*(G-ε)) := by
  obtain ⟨y,hy,hbound⟩ := separated_cluster_interface P x c ε G hε hgap hx hcrit hsep hk
  exact (Metric.infDist_le_dist_of_mem hy).trans (by simpa only [dist_eq_norm] using hbound)

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem escape_probability_nonneg (P : ℕ→ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ) :
    0≤escapeProbability P x c ε n := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (traceMass_nonneg P x n i) (by split_ifs <;> norm_num)

theorem escape_probability_le_one (P : ℕ→ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hdegree : ∀ j<n, 0<(P (j+1)).degree) : escapeProbability P x c ε n≤1 := by
  calc
    _ ≤ ∑ i : RootTraces P n, traceMass P x n i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : traceEscaped P x c ε n i
      · simp only [hi,ite_true,mul_one]; exact le_rfl
      · simp only [hi,ite_false,mul_zero]; exact traceMass_nonneg P x n i
    _ = 1 := traceMass_total P x n hdegree

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem persistent_cluster_interface_charge (p : ℂ[X]) (x c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hε : 0≤ε) (hgap : ε<G) (hJ : J≤k)
    (hx : x∈((Polynomial.derivative^[J]) p).roots)
    (hpersist : PersistentCluster p c ε G k r J) :
    predictableInterfaceCharge (outwardRow p J) x c ε J ≤
      (4*(r:ℝ)*ε^2/(G-ε))*clusterHarmonic k J := by
  let A : ℝ := 4*(r:ℝ)*ε^2/(G-ε)
  have hA : 0≤A := by dsimp [A]; positivity
  have hstart : x∈(outwardRow p J 0).roots := by simpa only [outwardRow,Nat.sub_zero] using hx
  calc
    _ ≤ ∑ j∈Finset.range J, A*(((k-J+j+1:ℕ):ℝ))⁻¹ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjJ := Finset.mem_range.mp hj
      obtain ⟨hinner,houter,hsep,_⟩ := persistent_parent_data p c ε G k r J hJ hpersist j hjJ
      have hβ : 0≤A*(((k-J+j+1:ℕ):ℝ))⁻¹ := mul_nonneg hA (by positivity)
      calc
        _ ≤ ∑ i : RootTraces (outwardRow p J) j,
            traceMass (outwardRow p J) x j i*(A*(((k-J+j+1:ℕ):ℝ))⁻¹) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (traceMass_nonneg _ x j i)
          split_ifs with hi
          · exact hβ
          · have hcrit : (outwardRow p J (j+1)).derivative.eval
                (tracePath (outwardRow p J) x j i (Fin.last j))=0 := by
              rw [outward_row_derivative p J j hjJ]
              exact (Polynomial.mem_roots'.mp (tracePath_actual _ x hstart j i (Fin.last j))).2
            have hb := separated_cluster_interface_infDist _ _ c ε G hε hgap
              (trace_endpoint_inside _ x c ε j i hi) hcrit hsep (by rw [hinner]; omega)
            rw [hinner,houter] at hb
            convert hb using 1 <;> first | rfl | (simp only [A,div_eq_mul_inv,mul_inv_rev]; ring)
        _ = _ := by
          rw [← Finset.sum_mul,traceMass_total _ x j
            (fun l hl => (persistent_parent_data p c ε G k r J hJ hpersist l (by omega)).2.2.2),one_mul]
    _ = _ := by rw [← Finset.mul_sum,cluster_harmonic_index_sum k J hJ]

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape

theorem persistent_cluster_escape_interface_first_exit (p : ℂ[X]) (x c o : ℂ)
    (ε G R : ℝ) (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hR : 0≤R) (hJ : J≤k)
    (hx : x∈((Polynomial.derivative^[J]) p).roots) (hxin : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (hdisk : ∀ w∈p.roots, ‖w-o‖≤R) :
    0≤escapeProbability (outwardRow p J) x c ε J ∧
    escapeProbability (outwardRow p J) x c ε J≤1 ∧
    escapeProbability (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J ∧
    predictableInterfaceCharge (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε))*clusterHarmonic k J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J≤
      2*R*escapeProbability (outwardRow p J) x c ε J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J≤
      2*R*((4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J) := by
  obtain ⟨hexit,hbudget⟩ := persistent_cluster_first_exit_source_disk
    p x c o ε G R k r J hε hgap hR hJ hx hxin hpersist hdisk
  exact ⟨escape_probability_nonneg _ x c ε J,
    escape_probability_le_one _ x c ε J
      (fun j hj => (persistent_parent_data p c ε G k r J hJ hpersist j hj).2.2.2),
    persistent_cluster_escape p x c ε G k r J hε hgap hJ hxin hpersist,
    persistent_cluster_interface_charge p x c ε G k r J hε hgap hJ hx hpersist,hexit,hbudget⟩

end DerivativeChainClusterEscape

end

set_option autoImplicit false
open scoped BigOperators
open Polynomial
open DerivativeChainClusterEscape

theorem solution (p : ℂ[X]) (x c o : ℂ)
    (ε G R : ℝ) (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hR : 0≤R) (hJ : J≤k)
    (hx : x∈((Polynomial.derivative^[J]) p).roots) (hxin : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (hdisk : ∀ w∈p.roots, ‖w-o‖≤R) :
    0≤escapeProbability (outwardRow p J) x c ε J ∧
    escapeProbability (outwardRow p J) x c ε J≤1 ∧
    escapeProbability (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J ∧
    predictableInterfaceCharge (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε))*clusterHarmonic k J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J≤
      2*R*escapeProbability (outwardRow p J) x c ε J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J≤
      2*R*((4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J) := by
  exact DerivativeChainClusterEscape.persistent_cluster_escape_interface_first_exit p x c o ε G R k r J hε hgap hR hJ hx hxin hpersist hdisk
