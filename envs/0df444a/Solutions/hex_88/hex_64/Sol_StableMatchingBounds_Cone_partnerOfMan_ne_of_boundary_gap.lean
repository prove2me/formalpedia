-- Prove2me | solution 1 for StableMatchingBounds.Cone.partnerOfMan_ne_of_boundary_gap
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:56:25.71333+00:00
-- url     : https://prove2.me/submissions/baa073cc-4459-4e7a-a0f8-0246c214418c

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_e2.hex_90.Thm_StableMatchingBounds_OutwardRotation_exists_kthForMan_of_boundary_gap
import Theorems.hex_89.hex_36.Thm_StableMatchingBounds_boundary_eq_iff_partnerOfMan_eq

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {k : ℕ} {S : Set smp.Man} (hk : 0 < k)
    (hGap : k ≤ dir.boundaryGap D E m)
    (hS : Cone.kthSupport D dir m k = some S)
    (v : smp.Man) (hv : v ∈ S) :
    (StableMatching.ofRotationLowerSet E).matching.partnerOfMan v ≠
      (StableMatching.ofRotationLowerSet D).matching.partnerOfMan v := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    obtain ⟨ρ, hρ, hρE⟩ := OutwardRotation.exists_kthForMan_of_boundary_gap D E dir m hk hGap
    have hSupport : Cone.kthSupport D dir m (k + 1) = some (Cone.principal ρ.val).support := by
      simp [Cone.kthSupport, Cone.kthPrincipal, hρ]
    rw [hSupport, Option.some.injEq] at hS
    subst S
    obtain ⟨σ, hσρ, hvσ⟩ := hv
    change σ ≤ ρ.val at hσρ
    have boundaryLtOfWitness (A B : LowerSet (Rotation smp)) {τ : Rotation smp}
        (hA : τ ∉ A) (hB : τ ∈ B) (hMan : τ.ContainsMan v) :
        boundary A v < boundary B v := by
      let cut (F : LowerSet (Rotation smp)) :=
        (F : Set (Rotation smp)) ∩ Rotation.manChain v
      have hSubset : cut A ⊆ cut B := by
        intro η hη
        rcases Rotation.le_total_of_containsMan v hη.2 hMan with hητ | hτη
        · exact ⟨B.lower hητ hB, hη.2⟩
        · exact (hA (A.lower hτη hη.1)).elim
      have hStrict : cut A ⊂ cut B :=
        lt_of_le_not_ge hSubset (fun h => hA (h ⟨hB, hMan⟩).1)
      exact Set.ncard_lt_ncard hStrict
    apply (boundary_eq_iff_partnerOfMan_eq E D v).not.mp
    cases dir with
    | forward =>
      have hσD : σ.toRotation ∉ D := (show ForwardRotation D from σ).property
      have hσE : σ.toRotation ∈ E :=
        E.lower ((OutwardRotation.forward_le_iff σ ρ.val).mp hσρ) hρE
      exact ne_of_gt (boundaryLtOfWitness D E hσD hσE hvσ)
    | backward =>
      have hσD : σ.toRotation ∈ D :=
        (OrderDual.ofDual (show BackwardRotation D from σ)).property
      have hσE : σ.toRotation ∉ E :=
        fun h => hρE (E.lower ((OutwardRotation.backward_le_iff σ ρ.val).mp hσρ) h)
      exact ne_of_lt (boundaryLtOfWitness E D hσE hσD hvσ)
