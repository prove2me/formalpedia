-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:43.395811+00:00
-- url     : https://prove2.me/submissions/096217be-a466-4813-bc1b-2f0df96b9948

import Theorems.hex_d9.hex_5f.Thm_FacilityIncompatibilities_UniformMatroid_lemma_6
set_option autoImplicit false

open scoped ENNReal

namespace FacilityIncompatibilities.UniformMatroid.MS4L5

variable {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)

theorem dist_nonneg (hI : I.Valid) (j : C) (i : F) : 0 ≤ I.dist j i := by
  have h := hI.d_triangle (Sum.inl j) (Sum.inr i) (Sum.inl j)
  rw [hI.d_self, hI.d_comm (Sum.inr i) (Sum.inl j)] at h
  unfold Instance.dist; linarith

theorem connCost_nonneg (hI : I.Valid) (σ : C → F) : 0 ≤ I.connCost σ :=
  Finset.sum_nonneg fun j _ => dist_nonneg I hI j (σ j)

theorem openCost_nonneg (hI : I.Valid) (X : Finset F) : 0 ≤ I.openCost X :=
  Finset.sum_nonneg fun i _ => hI.f_nonneg i

theorem A_eq_of_opt {X : Finset F} {σ : C → F} (h : I.IsOptAssignment X σ) :
    I.A X = ENNReal.ofReal (I.connCost σ) := by
  apply le_antisymm
  · exact iInf₂_le σ h.1
  · exact le_iInf₂ fun σ' h' => ENNReal.ofReal_le_ofReal (h.2 σ' h')

theorem exists_opt {X : Finset F} (hX : I.IsFeasible X) : ∃ σ, I.IsOptAssignment X σ := by
  classical
  obtain ⟨σ0, h0⟩ := hX
  have : Nonempty {σ : C → F // I.IsFeasibleAssignment X σ} := ⟨⟨σ0, h0⟩⟩
  obtain ⟨⟨σ, hσ⟩, hmin⟩ := Finite.exists_min (fun s : {σ : C → F // I.IsFeasibleAssignment X σ} =>
    I.connCost s.1)
  exact ⟨σ, hσ, fun σ' h' => hmin ⟨σ', h'⟩⟩

theorem fa_of_subset {X Y : Finset F} (hXY : X ⊆ Y) {σ : C → F} (h : I.IsFeasibleAssignment X σ) :
    I.IsFeasibleAssignment Y σ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun j => hXY (h1 j), fun i hi => ?_⟩
  by_cases hiX : i ∈ X
  · exact h2 i hiX
  · have : σ ⁻¹' {i} = ∅ := by
      ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hiX (h ▸ h1 j)
    rw [this]; exact I.M.empty_indep

theorem feas_of_subset {X Y : Finset F} (hXY : X ⊆ Y) (hX : I.IsFeasible X) : I.IsFeasible Y := by
  obtain ⟨σ, h⟩ := hX
  exact ⟨σ, fa_of_subset I hXY h⟩

noncomputable def Ar (X : Finset F) : ℝ := (I.A X).toReal

theorem Ar_nonneg (X : Finset F) : 0 ≤ Ar I X := ENNReal.toReal_nonneg

theorem A_ne_top {X : Finset F} (hX : I.IsFeasible X) : I.A X ≠ ⊤ := by
  obtain ⟨σ, hσ⟩ := exists_opt I hX
  rw [A_eq_of_opt I hσ]; exact ENNReal.ofReal_ne_top

theorem A_eq_ofReal {X : Finset F} (hX : I.IsFeasible X) : I.A X = ENNReal.ofReal (Ar I X) := by
  unfold Ar; rw [ENNReal.ofReal_toReal (A_ne_top I hX)]

theorem A_anti {X Y : Finset F} (hXY : X ⊆ Y) : I.A Y ≤ I.A X :=
  le_iInf₂ fun σ h => iInf₂_le σ (fa_of_subset I hXY h)

theorem Ar_anti {X Y : Finset F} (hXY : X ⊆ Y) (hX : I.IsFeasible X) : Ar I Y ≤ Ar I X :=
  ENNReal.toReal_mono (A_ne_top I hX) (A_anti I hXY)

theorem Ar_super (hI : I.Valid) (X Y : Finset F) (h : I.IsFeasible (X ∩ Y)) :
    Ar I X + Ar I Y ≤ Ar I (X ∪ Y) + Ar I (X ∩ Y) := by
  have hX : I.IsFeasible X := feas_of_subset I Finset.inter_subset_left h
  have hY : I.IsFeasible Y := feas_of_subset I Finset.inter_subset_right h
  have hU : I.IsFeasible (X ∪ Y) := feas_of_subset I Finset.subset_union_left hX
  have hs := lemma_6 I hI X Y
  rw [A_eq_ofReal I hX, A_eq_ofReal I hY, A_eq_ofReal I hU, A_eq_ofReal I h,
    ← ENNReal.ofReal_add (Ar_nonneg I _) (Ar_nonneg I _),
    ← ENNReal.ofReal_add (Ar_nonneg I _) (Ar_nonneg I _)] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Ar_nonneg I _) (Ar_nonneg I _))).1 hs

theorem cost_real (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) :
    I.cost X = ENNReal.ofReal (I.openCost X + Ar I X) := by
  unfold Instance.cost
  rw [A_eq_ofReal I hX, ENNReal.ofReal_add (openCost_nonneg I hI X) (Ar_nonneg I X)]

theorem cost_le_real (hI : I.Valid) {X Y : Finset F} (hX : I.IsFeasible X) (hY : I.IsFeasible Y)
    (h : I.cost X ≤ I.cost Y) : I.openCost X + Ar I X ≤ I.openCost Y + Ar I Y := by
  rw [cost_real I hI hX, cost_real I hI hY] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (openCost_nonneg I hI Y) (Ar_nonneg I Y))).1 h

theorem add_chain (hI : I.Valid) (S : Finset F) (hS : I.IsFeasible S) (T : Finset F)
    (hT : ∀ i ∈ T, i ∉ S) :
    Ar I S - Ar I (S ∪ T) ≤ ∑ i ∈ T, (Ar I S - Ar I (insert i S)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' haT ih =>
    have ih' := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    have haS : a ∉ S := hT a (Finset.mem_insert_self a T')
    have e1 : insert a S ∪ (S ∪ T') = S ∪ insert a T' := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have e2 : insert a S ∩ (S ∪ T') = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · subst h1; exact absurd h2 haS
        · subst h1; exact absurd h2 haT
        · exact h1
        · exact h1
      · intro h; exact ⟨Or.inr h, Or.inl h⟩
    have hsup := Ar_super I hI (insert a S) (S ∪ T') (by rw [e2]; exact hS)
    rw [e1, e2] at hsup
    rw [Finset.sum_insert haT]
    linarith

theorem main (hI : I.Valid) (S O : Finset F) (hS : I.IsLocalOpt S) (hO : I.IsFeasible O) :
    I.A S ≤ I.A O + ENNReal.ofReal (I.openCost O) := by
  have hSf : I.IsFeasible S := hS.1.1
  have hstep : ∀ i ∈ O \ S, Ar I S - Ar I (insert i S) ≤ I.f i := by
    intro i hi
    have hiS : i ∉ S := (Finset.mem_sdiff.1 hi).2
    have hf : I.IsFeasible (insert i S) := feas_of_subset I (Finset.subset_insert i S) hSf
    have h := cost_le_real I hI hSf hf (hS.1.2 i hiS)
    have ho : I.openCost (insert i S) = I.f i + I.openCost S := by
      unfold Instance.openCost; rw [Finset.sum_insert hiS]
    rw [ho] at h; linarith
  have hch := add_chain I hI S hSf (O \ S) (fun i hi => (Finset.mem_sdiff.1 hi).2)
  have hsum : ∑ i ∈ O \ S, (Ar I S - Ar I (insert i S)) ≤ ∑ i ∈ O \ S, I.f i :=
    Finset.sum_le_sum hstep
  have hfO : ∑ i ∈ O \ S, I.f i ≤ I.openCost O :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ => hI.f_nonneg i
  have hU : Ar I (S ∪ (O \ S)) ≤ Ar I O := by
    apply Ar_anti I _ hO
    intro x hx; by_cases h : x ∈ S
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
  have hreal : Ar I S ≤ Ar I O + I.openCost O := by linarith
  rw [A_eq_ofReal I hSf, A_eq_ofReal I hO, ← ENNReal.ofReal_add (Ar_nonneg I O) (openCost_nonneg I hI O)]
  exact ENNReal.ofReal_le_ofReal hreal

end FacilityIncompatibilities.UniformMatroid.MS4L5

open FacilityIncompatibilities.UniformMatroid in
theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (S O : Finset F) (hS : I.IsLocalOpt S) (hO : I.IsFeasible O) :
    I.A S ≤ I.A O + ENNReal.ofReal (I.openCost O) :=
  FacilityIncompatibilities.UniformMatroid.MS4L5.main I hI S O hS hO
