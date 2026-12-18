-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.exchange_marked_packing
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:05.619224+00:00
-- url     : https://prove2.me/submissions/80d27fd1-4778-4e97-8eda-7175d11cbd7f

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TetrahedronGeometry

variable {V : Type*} [DecidableEq V]


end TetrahedronGeometry


section MarkedPackingDef


end MarkedPackingDef


section OwnershipAndIntersection

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end OwnershipAndIntersection


section GeneralExchange

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

 theorem card_filter_not_disjoint_le_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (edges : α → Finset (Sym2 V)) (F : Finset (Sym2 V)) :
    (S.filter (fun x => ¬ Disjoint (edges x) F)).card ≤
      ∑ e ∈ F, (S.filter (fun x => e ∈ edges x)).card := by
  let L := S.filter (fun x => ¬ Disjoint (edges x) F)
  have h1 : L.card ≤ ∑ x ∈ L, ∑ e ∈ F, if e ∈ edges x then 1 else 0 := by
    calc
      L.card = ∑ _x ∈ L, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ L, ∑ e ∈ F, if e ∈ edges x then 1 else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        have hnd : ¬ Disjoint (edges x) F := (Finset.mem_filter.mp hx).2
        obtain ⟨e, hex, heF⟩ := Finset.not_disjoint_iff.mp hnd
        have hpos : 0 < (F.filter (fun e => e ∈ edges x)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hex⟩⟩
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
          mul_one]
        omega
  have h2 : ∑ x ∈ L, ∑ e ∈ F, (if e ∈ edges x then (1 : ℕ) else 0) =
      ∑ e ∈ F, (L.filter (fun x => e ∈ edges x)).card := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  have h3 : ∑ e ∈ F, (L.filter (fun x => e ∈ edges x)).card ≤
      ∑ e ∈ F, (S.filter (fun x => e ∈ edges x)).card := by
    apply Finset.sum_le_sum
    intro e _
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  exact h1.trans (h2 ▸ h3)


end GeneralExchange


section Step1

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step1


section Step2

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step2


section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]


end MainTheorems

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem solution (mp : MarkedPacking G₀)
    {X I : Finset (Finset V)} {F_owned F_other : Finset (Sym2 V)}
    (hXN : X ⊆ mp.N)
    (hI_pack : IsTrianglePacking G₀ I)
    (hI_card : I.card = X.card + 1)
    (hI_disj : Disjoint (packEdges I) (packEdges (mp.N \ X)))
    (hF_cover : packEdges I \ packEdges mp.N ⊆ F_owned ∪ F_other)
    (hF_owned : ∀ e ∈ F_owned,
      e ∈ packEdges (triMarksOwnedBy mp X) ∨ e ∈ tetPackEdges (tetMarksOwnedBy mp X)) :
    ∃ mp' : MarkedPacking G₀,
      mp'.N.card = mp.N.card + 1 ∧
      mp.M.card + mp.U.card ≤
        mp'.M.card + mp'.U.card +
          (triMarksOwnedBy mp X).card + (tetMarksOwnedBy mp X).card +
          F_owned.card + 2 * F_other.card := by
  let N_rem : Finset (Finset V) := mp.N \ X
  let N' : Finset (Finset V) := N_rem ∪ I
  have hN_rem_pack : IsTrianglePacking G₀ N_rem := mp.N_packing.subset Finset.sdiff_subset
  have hN'_pack : IsTrianglePacking G₀ N' := hN_rem_pack.union hI_pack hI_disj.symm
  have hN'_card : N'.card = mp.N.card + 1 := by
    have hdisj_NI : Disjoint N_rem I := hN_rem_pack.disjoint_of_disjoint_packEdges hI_disj.symm
    have hN_rem_card : N_rem.card + X.card = mp.N.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hXN]
    rw [Finset.card_union_of_disjoint hdisj_NI, hI_card]
    omega
  have hpack_N_rem : packEdges N_rem = packEdges mp.N \ packEdges X :=
    mp.N_packing.packEdges_sdiff hXN
  have hpack_N' : packEdges N' = (packEdges mp.N \ packEdges X) ∪ packEdges I := by
    rw [packEdges_union, hpack_N_rem]
  let M_surv : Finset (Finset V) := mp.M.filter (fun σ => Disjoint (triEdges σ) (packEdges X))
  let U_surv : Finset (TetData V) := mp.U.filter (fun u => Disjoint (tetEdges u.verts) (packEdges X))
  let M' : Finset (Finset V) := M_surv.filter (fun σ => Disjoint (triEdges σ) (packEdges I))
  let U' : Finset (TetData V) := U_surv.filter (fun u => Disjoint (tetEdges u.verts) (packEdges I))
  have hM'_sub_M : M' ⊆ mp.M := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hU'_sub_U : U' ⊆ mp.U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let mp' : MarkedPacking G₀ := {
    N := N'
    M := M'
    U := U'
    N_packing := hN'_pack
    M_packing := mp.M_packing.subset hM'_sub_M
    M_inter_card := by
      intro σ hσ
      have hσ_surv : σ ∈ M_surv := (Finset.mem_filter.mp hσ).1
      have hσ_disjI : Disjoint (triEdges σ) (packEdges I) := (Finset.mem_filter.mp hσ).2
      have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσ_surv).1
      have hσ_disjX : Disjoint (triEdges σ) (packEdges X) := (Finset.mem_filter.mp hσ_surv).2
      have hEq : triEdges σ ∩ packEdges N' = triEdges σ ∩ packEdges mp.N := by
        ext e
        simp only [hpack_N', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨heσ, ⟨heN, _⟩ | heI⟩
          · exact ⟨heσ, heN⟩
          · exact (Finset.disjoint_left.mp hσ_disjI heσ heI).elim
        · rintro ⟨heσ, heN⟩
          exact ⟨heσ, Or.inl ⟨heN, Finset.disjoint_left.mp hσ_disjX heσ⟩⟩
      rw [hEq]
      exact mp.M_inter_card σ hσM
    U_clique := fun u hu => mp.U_clique u (hU'_sub_U hu)
    U_disj := mp.U_disj.mono (Finset.coe_subset.mpr hU'_sub_U)
    U_owner := by
      intro u hu
      have hu_surv : u ∈ U_surv := (Finset.mem_filter.mp hu).1
      have hu_disjI : Disjoint (tetEdges u.verts) (packEdges I) := (Finset.mem_filter.mp hu).2
      have huU : u ∈ mp.U := (Finset.mem_filter.mp hu_surv).1
      have hu_disjX : Disjoint (tetEdges u.verts) (packEdges X) := (Finset.mem_filter.mp hu_surv).2
      obtain ⟨T, hTN, hTeq⟩ := mp.U_owner u huU
      have hTnotX : T ∉ X := by
        intro hTX
        obtain ⟨e, heT⟩ := triEdges_nonempty_of_card_three (mp.N_packing.1 T hTN).card_eq
        have heu : e ∈ tetEdges u.verts := (Finset.mem_inter.mp (hTeq ▸ heT)).1
        exact Finset.disjoint_left.mp hu_disjX heu (mem_packEdges_iff.mpr ⟨T, hTX, heT⟩)
      have hTN' : T ∈ N' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hTN, hTnotX⟩)
      refine ⟨T, hTN', ?_⟩
      have hEq : tetEdges u.verts ∩ packEdges N' = tetEdges u.verts ∩ packEdges mp.N := by
        ext e
        simp only [hpack_N', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨heu, ⟨heN, _⟩ | heI⟩
          · exact ⟨heu, heN⟩
          · exact (Finset.disjoint_left.mp hu_disjI heu heI).elim
        · rintro ⟨heu, heN⟩
          exact ⟨heu, Or.inl ⟨heN, Finset.disjoint_left.mp hu_disjX heu⟩⟩
      rw [hEq, hTeq]
    U_desig1_mem := fun u hu => mp.U_desig1_mem u (hU'_sub_U hu)
    U_desig2_mem := fun u hu => mp.U_desig2_mem u (hU'_sub_U hu)
    U_desig_vdisj := fun u hu => mp.U_desig_vdisj u (hU'_sub_U hu)
    U_desig1_notMem_M := fun u hu hmem =>
      mp.U_desig1_notMem_M u (hU'_sub_U hu) (packEdges_mono hM'_sub_M hmem)
    U_desig2_notMem_M := fun u hu hmem =>
      mp.U_desig2_notMem_M u (hU'_sub_U hu) (packEdges_mono hM'_sub_M hmem)
  }
  refine ⟨mp', hN'_card, ?_⟩
  -- Step 1 loss + Step 2 loss accounting
  have hM_split1 : M_surv.card + (triMarksOwnedBy mp X).card = mp.M.card := by
    simpa [M_surv, triMarksOwnedBy] using
      Finset.card_filter_add_card_filter_not (s := mp.M)
        (p := fun σ => Disjoint (triEdges σ) (packEdges X))
  have hU_split1 : U_surv.card + (tetMarksOwnedBy mp X).card = mp.U.card := by
    simpa [U_surv, tetMarksOwnedBy] using
      Finset.card_filter_add_card_filter_not (s := mp.U)
        (p := fun u => Disjoint (tetEdges u.verts) (packEdges X))
  let M_lost2 := M_surv.filter (fun σ => ¬ Disjoint (triEdges σ) (packEdges I))
  let U_lost2 := U_surv.filter (fun u => ¬ Disjoint (tetEdges u.verts) (packEdges I))
  have hM_split2 : M'.card + M_lost2.card = M_surv.card := by
    simpa [M', M_lost2] using
      Finset.card_filter_add_card_filter_not (s := M_surv)
        (p := fun σ => Disjoint (triEdges σ) (packEdges I))
  have hU_split2 : U'.card + U_lost2.card = U_surv.card := by
    simpa [U', U_lost2] using
      Finset.card_filter_add_card_filter_not (s := U_surv)
        (p := fun u => Disjoint (tetEdges u.verts) (packEdges I))
  -- Every surviving mark meeting `packEdges I` must meet a free inserted edge in `F_owned ∪ F_other`
  let F_all : Finset (Sym2 V) := F_owned ∪ F_other
  have hM_lost2_sub : M_lost2 ⊆ M_surv.filter (fun σ => ¬ Disjoint (triEdges σ) F_all) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨hσ.1, ?_⟩
    obtain ⟨e, heσ, heI⟩ := Finset.not_disjoint_iff.mp hσ.2
    have heNotN : e ∉ packEdges mp.N := by
      intro heN
      by_cases heX : e ∈ packEdges X
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hσ.1).2 heσ heX
      · have heRem : e ∈ packEdges N_rem := hpack_N_rem ▸ Finset.mem_sdiff.mpr ⟨heN, heX⟩
        exact Finset.disjoint_left.mp hI_disj heI heRem
    exact Finset.not_disjoint_iff.mpr ⟨e, heσ, hF_cover (Finset.mem_sdiff.mpr ⟨heI, heNotN⟩)⟩
  have hU_lost2_sub : U_lost2 ⊆ U_surv.filter (fun u => ¬ Disjoint (tetEdges u.verts) F_all) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    obtain ⟨e, heu, heI⟩ := Finset.not_disjoint_iff.mp hu.2
    have heNotN : e ∉ packEdges mp.N := by
      intro heN
      by_cases heX : e ∈ packEdges X
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hu.1).2 heu heX
      · have heRem : e ∈ packEdges N_rem := hpack_N_rem ▸ Finset.mem_sdiff.mpr ⟨heN, heX⟩
        exact Finset.disjoint_left.mp hI_disj heI heRem
    exact Finset.not_disjoint_iff.mpr ⟨e, heu, hF_cover (Finset.mem_sdiff.mpr ⟨heI, heNotN⟩)⟩
  have hM_dc : M_lost2.card ≤ ∑ e ∈ F_all, (M_surv.filter (fun σ => e ∈ triEdges σ)).card :=
    (Finset.card_le_card hM_lost2_sub).trans
      (card_filter_not_disjoint_le_sum M_surv triEdges F_all)
  have hU_dc : U_lost2.card ≤ ∑ e ∈ F_all, (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card :=
    (Finset.card_le_card hU_lost2_sub).trans
      (card_filter_not_disjoint_le_sum U_surv (fun u => tetEdges u.verts) F_all)
  have hM_edge : ∀ e : Sym2 V, (M_surv.filter (fun σ => e ∈ triEdges σ)).card ≤ 1 :=
    card_filter_mem_le_one_of_pairwise_disjoint M_surv triEdges
      (mp.M_packing.2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hU_edge : ∀ e : Sym2 V, (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card ≤ 1 :=
    card_filter_mem_le_one_of_pairwise_disjoint U_surv (fun u => tetEdges u.verts)
      (mp.U_disj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have howned_edge : ∀ e ∈ F_owned,
      (M_surv.filter (fun σ => e ∈ triEdges σ)).card +
        (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card ≤ 1 := by
    intro e he
    rcases hF_owned e he with heM | heU
    · have hM0 : M_surv.filter (fun σ => e ∈ triEdges σ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        rw [Finset.mem_filter] at hσ
        obtain ⟨σ₀, hσ₀, heσ₀⟩ := mem_packEdges_iff.mp heM
        have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσ.1).1
        have hσ₀M : σ₀ ∈ mp.M := (Finset.mem_filter.mp hσ₀).1
        have hEq : σ = σ₀ := owner_eq_of_mem_triEdges mp.M_packing hσM hσ₀M hσ.2 heσ₀
        exact (Finset.mem_filter.mp hσ₀).2 (hEq ▸ (Finset.mem_filter.mp hσ.1).2)
      rw [hM0, Finset.card_empty, zero_add]
      exact hU_edge e
    · have hU0 : U_surv.filter (fun u => e ∈ tetEdges u.verts) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨u₀, hu₀, heu₀⟩ := mem_tetPackEdges_iff.mp heU
        have huU : u ∈ mp.U := (Finset.mem_filter.mp hu.1).1
        have hu₀U : u₀ ∈ mp.U := (Finset.mem_filter.mp hu₀).1
        have hEq : u = u₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (mp.U_disj huU hu₀U hne) hu.2 heu₀
        exact (Finset.mem_filter.mp hu₀).2 (hEq ▸ (Finset.mem_filter.mp hu.1).2)
      rw [hU0, Finset.card_empty, add_zero]
      exact hM_edge e
  have hsum_split :
      ∑ e ∈ F_all,
          ((M_surv.filter (fun σ => e ∈ triEdges σ)).card +
            (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card) ≤
        F_owned.card + 2 * F_other.card := by
    have hEqF : F_all = F_owned ∪ (F_other \ F_owned) := by
      ext e; simp only [F_all, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisjF : Disjoint F_owned (F_other \ F_owned) := Finset.disjoint_sdiff
    rw [hEqF, Finset.sum_union hdisjF]
    have hs1 : ∑ e ∈ F_owned,
          ((M_surv.filter (fun σ => e ∈ triEdges σ)).card +
            (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card) ≤ F_owned.card := by
      calc
        ∑ e ∈ F_owned,
            ((M_surv.filter (fun σ => e ∈ triEdges σ)).card +
              (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card)
            ≤ ∑ _e ∈ F_owned, (1 : ℕ) := Finset.sum_le_sum howned_edge
        _ = F_owned.card := by simp
    have hs2 : ∑ e ∈ F_other \ F_owned,
          ((M_surv.filter (fun σ => e ∈ triEdges σ)).card +
            (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card) ≤ 2 * F_other.card := by
      calc
        ∑ e ∈ F_other \ F_owned,
            ((M_surv.filter (fun σ => e ∈ triEdges σ)).card +
              (U_surv.filter (fun u => e ∈ tetEdges u.verts)).card)
            ≤ ∑ _e ∈ F_other \ F_owned, (2 : ℕ) := by
              apply Finset.sum_le_sum
              intro e _
              have := hM_edge e
              have := hU_edge e
              omega
        _ = 2 * (F_other \ F_owned).card := by simp [Nat.mul_comm]
        _ ≤ 2 * F_other.card := Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.sdiff_subset)
    omega
  rw [Finset.sum_add_distrib] at hsum_split
  change mp.M.card + mp.U.card ≤
    M'.card + U'.card +
      (triMarksOwnedBy mp X).card + (tetMarksOwnedBy mp X).card +
      F_owned.card + 2 * F_other.card
  omega
