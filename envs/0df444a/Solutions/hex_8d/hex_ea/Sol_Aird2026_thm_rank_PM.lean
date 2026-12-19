-- Prove2me | solution 1 for Aird2026.thm_rank_PM
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:27:30.199721+00:00
-- url     : https://prove2.me/submissions/15d95a78-aedf-4751-91b4-06b9dc58f5c2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_51.hex_fd.Thm_Aird2026_lem_PM_upper
import Theorems.hex_a7.hex_fa.Thm_Aird2026_lem_PM_lower
import Theorems.hex_c0.hex_ec.Thm_Aird2026_lem_PM_units_rank

set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.mrank (Aird2026.PMnm n m) = Aird2026.grank (Aird2026.PGLnm n m) + Aird2026.omega m := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  haveI : Finite (Aird2026.PMnm n m) := Finite.of_surjective (Aird2026.scalarCon n m).mk' (Aird2026.scalarCon n m).mk'_surjective
  haveI : Fintype (Aird2026.PMnm n m) := Fintype.ofFinite _
  haveI : Fintype (Aird2026.PMnm n m)ˣ := Fintype.ofFinite _
  rw [← Aird2026.lem_PM_units_rank n m hn hm]
  have hne : {k : ℕ | ∃ S : Finset (Aird2026.PMnm n m), S.card = k ∧
      Submonoid.closure (S : Set (Aird2026.PMnm n m)) = ⊤}.Nonempty := by
    refine ⟨(Finset.univ : Finset (Aird2026.PMnm n m)).card, Finset.univ, rfl, ?_⟩
    rw [eq_top_iff]; intro x _; exact Submonoid.subset_closure (by simp)
  have hneG : {k : ℕ | ∃ S : Finset (Aird2026.PMnm n m)ˣ, S.card = k ∧
      Subgroup.closure (S : Set (Aird2026.PMnm n m)ˣ) = ⊤}.Nonempty := by
    refine ⟨(Finset.univ : Finset (Aird2026.PMnm n m)ˣ).card, Finset.univ, rfl, ?_⟩
    rw [eq_top_iff]; intro x _; exact Subgroup.subset_closure (by simp)
  apply le_antisymm
  · -- upper bound
    obtain ⟨T, hT, hcl⟩ := Aird2026.lem_PM_upper n m hn hm
    obtain ⟨G, hGc, hGg⟩ := Nat.sInf_mem hneG
    have hG : Aird2026.grank ((Aird2026.PMnm n m)ˣ) = G.card := by
      unfold Aird2026.grank; exact hGc.symm
    set S0 : Finset (Aird2026.PMnm n m) := G.image Units.val ∪ T with hS0
    have hunits : ∀ u : (Aird2026.PMnm n m)ˣ, (u : Aird2026.PMnm n m) ∈ Submonoid.closure (S0 : Set _) := by
      let H : Subgroup (Aird2026.PMnm n m)ˣ :=
        { carrier := {u | (u : Aird2026.PMnm n m) ∈ Submonoid.closure (S0 : Set _)}
          mul_mem' := fun {a b} ha hb => by simpa using Submonoid.mul_mem _ ha hb
          one_mem' := by simpa using Submonoid.one_mem _
          inv_mem' := fun {a} ha => by
            have h1 : a⁻¹ = a ^ (orderOf a - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [mul_pow_sub_one (orderOf_pos a).ne']
              exact pow_orderOf_eq_one a
            have h2 : ((a⁻¹ : (Aird2026.PMnm n m)ˣ) : Aird2026.PMnm n m) ∈ Submonoid.closure (S0 : Set _) := by
              rw [h1, Units.val_pow_eq_pow_val]
              exact Submonoid.pow_mem _ ha _
            exact h2 }
      have : Subgroup.closure (G : Set (Aird2026.PMnm n m)ˣ) ≤ H := by
        rw [Subgroup.closure_le]
        intro u hu
        apply Submonoid.subset_closure
        have : (u : Aird2026.PMnm n m) ∈ S0 :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hu))
        exact this
      intro u
      have hu : u ∈ Subgroup.closure (G : Set (Aird2026.PMnm n m)ˣ) := by rw [hGg]; trivial
      exact this hu
    have hS0top : Submonoid.closure (S0 : Set (Aird2026.PMnm n m)) = ⊤ := by
      rw [eq_top_iff, ← hcl]
      apply Submonoid.closure_le.mpr
      rintro x (hx | hx)
      · obtain ⟨u, rfl⟩ := (show IsUnit x from hx)
        exact hunits u
      · exact Submonoid.subset_closure (by simp [hS0, hx])
    have h1 : Aird2026.mrank (Aird2026.PMnm n m) ≤ S0.card := Nat.sInf_le ⟨S0, rfl, hS0top⟩
    have h2 : S0.card ≤ G.card + T.card := by
      calc S0.card ≤ (G.image Units.val).card + T.card := Finset.card_union_le _ _
        _ ≤ G.card + T.card := by
          have := Finset.card_image_le (s := G) (f := Units.val)
          omega
    omega
  · -- lower bound
    obtain ⟨S, hSc, hSg⟩ := Nat.sInf_mem hne
    have hrank : Aird2026.mrank (Aird2026.PMnm n m) = S.card := by
      unfold Aird2026.mrank; exact hSc.symm
    have hom := Aird2026.lem_PM_lower n m hn hm S hSg
    set G' : Finset (Aird2026.PMnm n m)ˣ := Finset.univ.filter (fun u => (u : Aird2026.PMnm n m) ∈ S) with hG'
    have key : ∀ l : List (Aird2026.PMnm n m), (∀ x ∈ l, x ∈ S) → IsUnit l.prod →
        ∃ v ∈ Subgroup.closure (G' : Set (Aird2026.PMnm n m)ˣ), (v : Aird2026.PMnm n m) = l.prod := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨1, Subgroup.one_mem _, by simp⟩
      | cons a l ih =>
        intro hl hu
        rw [List.prod_cons] at hu
        have ha : IsUnit a := isUnit_of_mul_isUnit_left hu
        have hl' : IsUnit l.prod := isUnit_of_mul_isUnit_right hu
        obtain ⟨v, hv, hve⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hl'
        refine ⟨ha.unit * v, Subgroup.mul_mem _ (Subgroup.subset_closure ?_) hv, ?_⟩
        · simp [hG', ha.unit_spec, hl a (List.mem_cons_self)]
        · simp [hve, ha.unit_spec]
    have hgen : Subgroup.closure (G' : Set (Aird2026.PMnm n m)ˣ) = ⊤ := by
      rw [eq_top_iff]; intro u _
      have hmem : (u : Aird2026.PMnm n m) ∈ Submonoid.closure (S : Set _) := by rw [hSg]; trivial
      obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hmem
      obtain ⟨v, hv, hve⟩ := key l hl (by rw [hp]; exact u.isUnit)
      have : v = u := Units.ext (by rw [hve, hp])
      rw [← this]; exact hv
    have hgr : Aird2026.grank ((Aird2026.PMnm n m)ˣ) ≤ G'.card := Nat.sInf_le ⟨G', rfl, hgen⟩
    have hGS : G'.card ≤ (S.filter (fun x => IsUnit x)).card := by
      refine Finset.card_le_card_of_injOn (fun u => (u : Aird2026.PMnm n m)) ?_ ?_
      · intro u hu
        simp only [hG', Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu
        simp [hu]
      · intro a _ b _ h; exact Units.ext h
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => IsUnit x)
    have hdiff : ((S : Set (Aird2026.PMnm n m)) \ {x | IsUnit x}) = ↑(S.filter (fun x => ¬ IsUnit x)) := by
      ext x; simp
    rw [hdiff, Set.ncard_coe_finset] at hom
    omega
