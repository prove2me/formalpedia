-- Prove2me | solution 1 for NSWUGHard.Obj.budget_no
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:50.145255+00:00
-- url     : https://prove2.me/submissions/3d91ff3a-a08a-4fc8-b22b-2f4b7114885c

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

open NSWUGHard NSWUGHard.Family2Instance

namespace NSWUGHard.Obj.BudgetNo_pf

variable (ε : ℚ) (I : Family2Instance)

/-- agents holding a large good of their own group -/
def own (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) (u : Fin I.inst.n) : Prop :=
  ∃ g, X g = some u ∧ I.large g = some (I.group u)

def Gj (j : Fin I.k) : Finset (Fin I.inst.m) := Finset.univ.filter (fun g => I.large g = some j)
def Nj (j : Fin I.k) : Finset (Fin I.inst.n) := Finset.univ.filter (fun u => I.group u = j)

lemma card_T_le (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) (j : Fin I.k) :
    ((Nj I j).filter (fun u => own I X u)).card ≤ (Gj I j).card := by
  classical
  rcases Finset.eq_empty_or_nonempty ((Nj I j).filter (fun u => own I X u)) with h0 | ⟨u0, hu0⟩
  · rw [h0]; exact Nat.zero_le _
  have : Nonempty (Fin I.inst.m) := by
    simp only [Finset.mem_filter] at hu0
    obtain ⟨g0, -⟩ := hu0.2
    exact ⟨g0⟩
  refine Finset.card_le_card_of_injOn (fun u => if h : own I X u then Classical.choose h else
    Classical.arbitrary _) ?_ ?_
  · intro u hu
    simp only [Nj, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu
    obtain ⟨hgu, hown⟩ := hu
    simp only [Gj, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hown]
    rw [(Classical.choose_spec hown).2, hgu]
  · intro u hu v hv huv
    simp only [Nj, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu hv
    simp only [dif_pos hu.2, dif_pos hv.2] at huv
    have h1 := (Classical.choose_spec hu.2).1
    have h2 := (Classical.choose_spec hv.2).1
    rw [huv] at h1
    rw [h1] at h2
    exact Option.some_injective _ h2

end NSWUGHard.Obj.BudgetNo_pf

open NSWUGHard.Obj.BudgetNo_pf in
theorem solution (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (I : Family2Instance)
    (h : fam2NoProp ε I) (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) :
    budgetedWelfare I.inst.realVal (fun _ => 3 * (1 - (ε : ℝ)) / (I.inst.n : ℝ)) X ≤
      227 / 81 + ε := by
  classical
  obtain ⟨hF, hNo⟩ := h
  obtain ⟨hn, hnn, -, hlarge, hval, -⟩ := hF
  -- choose T''_j
  have hex : ∀ j : Fin I.k, ∃ T : Finset (Fin I.inst.n),
      (Nj I j).filter (fun u => own I X u) ⊆ T ∧ T ⊆ Nj I j ∧ T.card = (Gj I j).card := by
    intro j
    refine Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) (card_T_le I X j) ?_
    have := hlarge j
    simp only [Gj, Nj] at this ⊢
    omega
  choose T hTsub hTsup hTcard using hex
  -- bijections
  let e : ∀ j, {g // g ∈ Gj I j} ≃ {u // u ∈ T j} := fun j =>
    ((Gj I j).equivFin.trans (finCongr (hTcard j).symm)).trans (T j).equivFin.symm
  have memG : ∀ g (h : (I.large g).isSome), g ∈ Gj I ((I.large g).get h) := by
    intro g h; simp [Gj]
  let X2 : Allocation (Fin I.inst.n) (Fin I.inst.m) := fun g =>
    if h : (I.large g).isSome then some (e ((I.large g).get h) ⟨g, memG g h⟩).1 else X g
  let T2 : Finset (Fin I.inst.n) := Finset.univ.filter (fun u => u ∈ T (I.group u))
  have hTgrp : ∀ j u, u ∈ T j → I.group u = j := by
    intro j u hu
    have := hTsup j hu
    simpa [Nj] using this
  have hA : ∀ g u, X2 g = some u → (I.large g).isSome → u ∈ T2 := by
    intro g u hg hs
    simp only [X2, dif_pos hs, Option.some.injEq] at hg
    have hmem := (e ((I.large g).get hs) ⟨g, memG g hs⟩).2
    rw [hg] at hmem
    simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [hTgrp _ _ hmem]
  have hBV : ∀ u, u ∉ T2 → bundleValue I.inst.realVal X2 u = bundleValue I.inst.realVal X u := by
    intro u hu
    unfold bundleValue
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases hs : (I.large g).isSome
    · have h1 : ¬ X2 g = some u := fun hg => hu (hA g u hg hs)
      rw [if_neg h1]
      split_ifs with hXg
      · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
        have hv := hval g j u hj
        show (0:ℝ) = ((I.inst.val u g : ℚ) : ℝ)
        rw [hv]
        split_ifs with hgu
        · exfalso; apply hu
          have hown : own I X u := ⟨g, hXg, by rw [hj, hgu]⟩
          have : u ∈ T j := hTsub j (by simp [Nj, hgu, hown])
          simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [hgu]
        · simp
      · rfl
    · have : X2 g = X g := by simp only [X2, dif_neg hs]
      rw [this]
  have hVLR : valuedLargeRecipients ε I X2 = T2 := by
    ext u
    simp only [valuedLargeRecipients, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, hs, -⟩
      exact hA g u hg hs
    · intro hu
      have hu' : u ∈ T (I.group u) := by simpa [T2] using hu
      set j := I.group u with hj
      set g := (e j).symm ⟨u, hu'⟩ with hgdef
      have hgj : I.large g.1 = some j := by
        have := g.2; simpa [Gj] using this
      have hs : (I.large g.1).isSome := by rw [hgj]; rfl
      refine ⟨g.1, ?_, hs, ?_⟩
      · simp only [X2, dif_pos hs]
        have hget : (I.large g.1).get hs = j := by simp [hgj]
        congr 1
        have key : ∀ (j' : Fin I.k) (hj' : j' = j) (hm : g.1 ∈ Gj I j'),
            ((e j') ⟨g.1, hm⟩).1 = u := by
          rintro j' rfl hm
          have : (⟨g.1, hm⟩ : {x // x ∈ Gj I j}) = g := Subtype.ext rfl
          rw [this, hgdef, Equiv.apply_symm_apply]
        exact key _ hget _
      · rw [hval g.1 j u hgj, if_pos hj.symm]
  have hT2card : T2.card = ∑ j, (T j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := I.group) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    ext u
    simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact h1
    · intro h1; exact ⟨by rw [hTgrp j u h1]; exact h1, hTgrp j u h1⟩
  have hNsum : ∑ j, (Nj I j).card = I.inst.n := by
    have := Finset.card_eq_sum_card_fiberwise (f := I.group) (s := (Finset.univ : Finset (Fin I.inst.n)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have h3 : 3 * T2.card = 2 * I.inst.n := by
    rw [hT2card, Finset.mul_sum]
    rw [show ∑ j, 3 * (T j).card = ∑ j, 2 * (Nj I j).card from
      Finset.sum_congr rfl (fun j _ => by
        rw [hTcard j]
        have := hlarge j
        simpa [Gj, Nj] using this)]
    rw [← Finset.mul_sum, hNsum]
  have hNo2 := hNo X2 (by rw [hVLR]; exact h3)
  rw [hVLR] at hNo2
  have hrest : ∑ u ∈ Finset.univ.filter (fun u => u ∉ T2), bundleValue I.inst.realVal X u ≤
      65 / 81 + 3 * (ε : ℝ) := by
    refine le_trans (le_of_eq ?_) hNo2
    refine Finset.sum_congr rfl (fun u hu => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [hBV u hu]
  have hnR : (0 : ℝ) < I.inst.n := by exact_mod_cast hn
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  set b : ℝ := 3 * (1 - (ε : ℝ)) / (I.inst.n : ℝ) with hb
  have hb0 : 0 ≤ b := by rw [hb]; apply div_nonneg <;> linarith
  unfold budgetedWelfare
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ T2)]
  have e1 : ∑ u ∈ Finset.univ.filter (fun u => u ∈ T2), min (bundleValue I.inst.realVal X u) b
      ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∈ T2), b :=
    Finset.sum_le_sum (fun u _ => min_le_right _ _)
  have e2 : ∑ u ∈ Finset.univ.filter (fun u => u ∉ T2), min (bundleValue I.inst.realVal X u) b
      ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∉ T2), bundleValue I.inst.realVal X u :=
    Finset.sum_le_sum (fun u _ => min_le_left _ _)
  have e3 : ∑ u ∈ Finset.univ.filter (fun u => u ∈ T2), b = 2 * (1 - (ε : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h3' : (3 : ℝ) * T2.card = 2 * I.inst.n := by exact_mod_cast h3
    rw [hb]; field_simp; linear_combination (1 - (ε:ℝ)) * h3'
  linarith
