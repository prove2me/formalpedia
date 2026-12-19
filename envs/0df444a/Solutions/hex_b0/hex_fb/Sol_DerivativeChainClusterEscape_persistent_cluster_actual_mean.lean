-- Prove2me | solution 1 for DerivativeChainClusterEscape.persistent_cluster_actual_mean
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:17:09.720928+00:00
-- url     : https://prove2.me/submissions/4b74d16d-f792-480f-993f-f040f4c2d4c5

import Mathlib
import Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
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

theorem positive_inner_degree (P : ℂ[X]) (c : ℂ) (ε : ℝ)
    (hk : 0 < (innerRoots P c ε).card) : 0 < P.degree := by
  have hcard : (innerRoots P c ε).card ≤ P.roots.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  apply Polynomial.natDegree_pos_iff_degree_pos.mp
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
  exact hk.trans_le hcard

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

theorem tracePath_mean (P : ℕ → ℂ[X]) (x : ℂ) (hx : x ∈ (P 0).roots) (n : ℕ)
    (hdegree : ∀ j<n, 0 < (P (j+1)).degree)
    (hcritical : ∀ j<n, ∀ w ∈ (P j).roots, (P (j+1)).derivative.eval w=0) :
    (∑ i : RootTraces P n, (traceMass P x n i:ℂ)*tracePath P x n i (Fin.last n))=x := by
  induction n with
  | zero => simp [RootTraces,traceMass,tracePath]
  | succ n ih =>
    have hmean (i : RootTraces P n) :
        (∑ w : (P (n+1)).roots.toFinset,
          (DerivativeChain.rootProbability (P (n+1)) (tracePath P x n i (Fin.last n)) w:ℂ)*(w:ℂ))=
            tracePath P x n i (Fin.last n) := by
      simpa only [Complex.real_smul] using DerivativeChain.rootProbability_mean (hdegree n (by omega))
        (hcritical n (by omega) _ (tracePath_actual P x hx n i (Fin.last n)))
    simp only [traceMass,tracePath,Fin.snoc_last,Complex.ofReal_mul]
    change (∑ ij : RootTraces P n × (P (n+1)).roots.toFinset,
      (traceMass P x n ij.1:ℂ)*(DerivativeChain.rootProbability (P (n+1))
        (tracePath P x n ij.1 (Fin.last n)) ij.2:ℂ)*(ij.2:ℂ))=x
    simp only [Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,hmean]
    exact ih (fun j hj => hdegree j (by omega)) (fun j hj => hcritical j (by omega))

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

theorem persistent_cluster_actual_mean (p : ℂ[X]) (x c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hJ : J≤k) (hx : x∈((Polynomial.derivative^[J]) p).roots)
    (hpersist : PersistentCluster p c ε G k r J) :
    (∑ i : RootTraces (outwardRow p J) J, traceMass (outwardRow p J) x J i)=1 ∧
      (∀ i : RootTraces (outwardRow p J) J, 0≤traceMass (outwardRow p J) x J i) ∧
      (∀ i : RootTraces (outwardRow p J) J, ∀ j,
        tracePath (outwardRow p J) x J i j∈((Polynomial.derivative^[J-j.val]) p).roots) ∧
      (∑ i : RootTraces (outwardRow p J) J,
        (traceMass (outwardRow p J) x J i:ℂ)*
          tracePath (outwardRow p J) x J i (Fin.last J))=x := by
  have hstart : x∈(outwardRow p J 0).roots := by simpa only [outwardRow,Nat.sub_zero] using hx
  have hd : ∀ j<J, 0<(outwardRow p J (j+1)).degree :=
    fun j hj => (persistent_parent_data p c ε G k r J hJ hpersist j hj).2.2.2
  refine ⟨traceMass_total _ x J hd,traceMass_nonneg _ x J,
    tracePath_actual _ x hstart J,tracePath_mean _ x hstart J hd ?_⟩
  intro j hj w hw
  rw [outward_row_derivative p J j hj]
  exact (Polynomial.mem_roots'.mp hw).2

end
end DerivativeChainClusterEscape

end

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
open DerivativeChainClusterEscape

theorem solution (p : ℂ[X]) (x c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hJ : J≤k) (hx : x∈((Polynomial.derivative^[J]) p).roots)
    (hpersist : PersistentCluster p c ε G k r J) :
    (∑ i : RootTraces (outwardRow p J) J, traceMass (outwardRow p J) x J i)=1 ∧
      (∀ i : RootTraces (outwardRow p J) J, 0≤traceMass (outwardRow p J) x J i) ∧
      (∀ i : RootTraces (outwardRow p J) J, ∀ j,
        tracePath (outwardRow p J) x J i j∈((Polynomial.derivative^[J-j.val]) p).roots) ∧
      (∑ i : RootTraces (outwardRow p J) J,
        (traceMass (outwardRow p J) x J i:ℂ)*
          tracePath (outwardRow p J) x J i (Fin.last J))=x := by
  exact DerivativeChainClusterEscape.persistent_cluster_actual_mean p x c ε G k r J hJ hx hpersist
