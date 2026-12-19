-- Prove2me | solution 1 for DistPrefMarket.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T17:04:32.874892+00:00
-- url     : https://prove2.me/submissions/0d38c194-25c1-4854-9789-55ad702220aa

import Mathlib
import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace P1DPM2
open DistPrefMarket

/-- symmetric exchange for a finite base family -/
lemma symm_exch {α : Type*} [DecidableEq α] (E : Finset α) (F : Set (Finset α))
    (h : IsMatroidBases E F) {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) {a : α}
    (ha : a ∈ A \ B) :
    ∃ b ∈ B \ A, insert b (A.erase a) ∈ F ∧ insert a (B.erase b) ∈ F := by
  classical
  obtain ⟨hne, hsub, hex⟩ := h
  let P : Set α → Prop := fun S => ∃ X ∈ F, (X : Set α) = S
  have hPex : Matroid.ExchangeProperty P := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ e he
    have he' : e ∈ X \ Y := by simpa using he
    obtain ⟨f, hf, hfF⟩ := hex X hX Y hY e he'
    refine ⟨f, by simpa using hf, insert f (X.erase e), hfF, ?_⟩
    simp [Finset.coe_insert, Finset.coe_erase]
  let M : Matroid α := Matroid.ofIsBaseOfFinite (E := (E : Set α)) E.finite_toSet P
    (by obtain ⟨X, hX⟩ := hne; exact ⟨X, X, hX, rfl⟩) hPex
    (by rintro _ ⟨X, hX, rfl⟩; exact_mod_cast hsub X hX)
  have hMB : ∀ S, M.IsBase S ↔ P S := fun S => Iff.rfl
  have hAb : M.IsBase (A : Set α) := (hMB _).2 ⟨A, hA, rfl⟩
  have hBb : M.IsBase (B : Set α) := (hMB _).2 ⟨B, hB, rfl⟩
  have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
  have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
  have haE : a ∈ M.E := by
    show a ∈ (E : Set α); exact_mod_cast hsub A hA haA
  have hC := hBb.fundCircuit_isCircuit haE (by exact_mod_cast haB)
  have hK := Matroid.fundCocircuit_isCocircuit (M := M) (e := a) (B := (A : Set α))
    (by exact_mod_cast haA) hAb
  have hne2 : (M.fundCircuit a (B : Set α) ∩ M.fundCocircuit a (A : Set α)).Nonempty :=
    ⟨a, M.mem_fundCircuit a _, M.mem_fundCocircuit a _⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hC.isCocircuit_inter_nontrivial hK hne2
  -- pick the one different from a
  obtain ⟨b, hbC, hbK, hba⟩ : ∃ b, b ∈ M.fundCircuit a (B : Set α) ∧
      b ∈ M.fundCocircuit a (A : Set α) ∧ b ≠ a := by
    by_cases hxa : x = a
    · exact ⟨y, hy.1, hy.2, fun h => hxy (hxa.trans h.symm)⟩
    · exact ⟨x, hx.1, hx.2, hxa⟩
  have hbB : b ∈ B := by
    have := M.fundCircuit_subset_insert a (B : Set α) hbC
    rcases this with h | h
    · exact absurd h hba
    · exact_mod_cast h
  have hbA : b ∉ A := by
    have := M.fundCocircuit_subset_insert_compl a (A : Set α) hbK
    rcases this with h | h
    · exact absurd h hba
    · exact fun h' => h.2 (by exact_mod_cast h')
  -- B side
  have hI1 : M.Indep (insert a (B : Set α) \ {b}) := by
    rw [← hBb.indep.mem_fundCircuit_iff (by rw [hBb.closure_eq]; exact haE)
      (by exact_mod_cast haB)]
    exact hbC
  have hB1 := hBb.exchange_isBase_of_indep' (by exact_mod_cast hbB) (by exact_mod_cast haB) hI1
  -- A side
  have hbE : b ∈ M.E := by
    show b ∈ (E : Set α); exact_mod_cast hsub B hB hbB
  have hab : a ∈ M.fundCircuit b (A : Set α) :=
    (hAb.mem_fundCocircuit_iff_mem_fundCircuit).1 hbK
  have hI2 : M.Indep (insert b (A : Set α) \ {a}) := by
    rw [← hAb.indep.mem_fundCircuit_iff (by rw [hAb.closure_eq]; exact hbE)
      (by exact_mod_cast hbA)]
    exact hab
  have hA1 := hAb.exchange_isBase_of_indep' (by exact_mod_cast haA) (by exact_mod_cast hbA) hI2
  refine ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := (hMB _).1 hA1
    convert hX using 1
    apply Finset.coe_injective
    rw [hXe]; push_cast
    ext z; simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff, Finset.mem_coe]
    aesop
  · obtain ⟨X, hX, hXe⟩ := (hMB _).1 hB1
    convert hX using 1
    apply Finset.coe_injective
    rw [hXe]; push_cast
    ext z; simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff, Finset.mem_coe]
    aesop

variable {Student : Type*} [Fintype Student] [DecidableEq Student]

lemma sp_trans (M : SchoolModel Student) {A B C : Finset Student}
    (h1 : StrictPref M A B) (h2 : StrictPref M B C) : StrictPref M A C :=
  ⟨M.pref_trans h1.1 h2.1, fun h => h2.2 (M.pref_trans h h1.1)⟩

noncomputable def mu (M : SchoolModel Student) (C : Finset Student) : ℕ := by
  classical
  exact (Finset.univ.filter (fun D => StrictPref M D C)).card

lemma mu_lt (M : SchoolModel Student) {D C : Finset Student} (h : StrictPref M D C) :
    mu M D < mu M C := by
  classical
  unfold mu
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨D, by simpa using h, fun h' => (Finset.mem_filter.mp h').2.2 (Finset.mem_filter.mp h').2.1⟩
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
    exact sp_trans M hE h

lemma nw_sub (M : SchoolModel Student) {T C X : Finset Student}
    (hC : C ∈ nonwastefulSets M T) (hX : X ∈ nonwastefulSets M T) (hq : M.q ≤ T.card)
    {D : Finset Student} (hD : D ∈ nonwastefulSets M (C ∪ X)) : D ∈ nonwastefulSets M T := by
  obtain ⟨hCT, hCc⟩ := hC
  obtain ⟨hXT, hXc⟩ := hX
  obtain ⟨hDs, hDc⟩ := hD
  refine ⟨hDs.trans (Finset.union_subset hCT hXT), ?_⟩
  have : M.q ≤ (C ∪ X).card := by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := C) (s₂ := X)); omega
  rw [hDc]; omega

lemma dom (M : SchoolModel Student) (hub : HasUpperBound M) {T X : Finset Student}
    (hX : X ∈ frontier M T) : ∀ C ∈ nonwastefulSets M T, M.pref X C := by
  classical
  have key : ∀ n, ∀ C, mu M C = n → C ∈ nonwastefulSets M T → M.pref X C := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C hCn hC
      by_contra hXC
      by_cases hCX : M.pref C X
      · exact hX.2 ⟨C, hC, hCX, hXC⟩
      by_cases hq : M.q ≤ T.card
      · have hCc : C.card = M.q := by rw [hC.2]; omega
        have hXc : X.card = M.q := by rw [hX.1.2]; omega
        obtain ⟨D, hD, hD'⟩ := hub C X hCc hXc ⟨hCX, hXC⟩
        have hDT := nw_sub M hC hX.1 hq hD
        rcases hD' with h | h
        · have := ih (mu M D) (hCn ▸ mu_lt M h) D rfl hDT
          exact hXC (M.pref_trans this h.1)
        · exact hX.2 ⟨D, hDT, h⟩
      · have e1 : C = T := Finset.eq_of_subset_of_card_le hC.1 (by rw [hC.2]; omega)
        have e2 : X = T := Finset.eq_of_subset_of_card_le hX.1.1 (by rw [hX.1.2]; omega)
        exact hXC (e1 ▸ e2 ▸ M.pref_refl _)
  exact fun C hC => key _ C rfl hC

lemma into_frontier (M : SchoolModel Student) (hub : HasUpperBound M) {T X Z : Finset Student}
    (hX : X ∈ frontier M T) (hZ : Z ∈ nonwastefulSets M T) (hZX : M.pref Z X) :
    Z ∈ frontier M T := by
  refine ⟨hZ, ?_⟩
  rintro ⟨W, hW, hW1, hW2⟩
  exact hW2 (M.pref_trans hZX (dom M hub hX W hW))

end P1DPM2

open DistPrefMarket P1DPM2 in
theorem solution {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M) :
    HasMaximizer M ↔ ∀ A, IsMatroidBases A (frontier M A) := by
  classical
  constructor
  · intro hmax T
    refine ⟨?_, fun X hX => hX.1.1, ?_⟩
    · -- nonempty
      obtain ⟨C0, hC0s, hC0c⟩ := Finset.exists_subset_card_eq (s := T) (n := min M.q T.card)
        (min_le_right _ _)
      have hne : (Finset.univ.filter (fun C => C ∈ nonwastefulSets M T)).Nonempty :=
        ⟨C0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hC0s, hC0c⟩⟩
      obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ (mu M) hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC hmin
      refine ⟨C, hC, ?_⟩
      rintro ⟨D, hD, hDC⟩
      exact absurd (hmin D hD) (not_le.mpr (mu_lt M hDC))
    · -- exchange, by induction on |X \ Y|
      have key : ∀ n, ∀ X ∈ frontier M T, ∀ Y ∈ frontier M T, (X \ Y).card = n →
          ∀ e ∈ X \ Y, ∃ f ∈ Y \ X, insert f (X.erase e) ∈ frontier M T := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro X hX Y hY hn e he
          have hXY : X ≠ Y := by rintro rfl; simp at he
          have hq : M.q ≤ T.card := by
            by_contra hq
            have e1 : X = T := Finset.eq_of_subset_of_card_le hX.1.1 (by rw [hX.1.2]; omega)
            have e2 : Y = T := Finset.eq_of_subset_of_card_le hY.1.1 (by rw [hY.1.2]; omega)
            exact hXY (e1.trans e2.symm)
          have hXc : X.card = M.q := by rw [hX.1.2]; omega
          have hYc : Y.card = M.q := by rw [hY.1.2]; omega
          obtain ⟨a, haXY, b, hbYX, h1, h2⟩ := hmax X Y hXY hXc hYc (fun C hC =>
            ⟨dom M hub hX C (nw_sub M hX.1 hY.1 hq hC), dom M hub hY C (nw_sub M hX.1 hY.1 hq hC)⟩)
          obtain ⟨haX, haY⟩ := Finset.mem_sdiff.mp haXY
          obtain ⟨hbY, hbX⟩ := Finset.mem_sdiff.mp hbYX
          have hqpos := M.q_pos
          have nwX : insert b (X.erase a) ∈ nonwastefulSets M T := by
            refine ⟨Finset.insert_subset (hY.1.1 hbY) ((Finset.erase_subset _ _).trans hX.1.1), ?_⟩
            rw [Finset.card_insert_of_notMem (fun h => hbX (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem haX, hXc]; omega
          have nwY : insert a (Y.erase b) ∈ nonwastefulSets M T := by
            refine ⟨Finset.insert_subset (hX.1.1 haX) ((Finset.erase_subset _ _).trans hY.1.1), ?_⟩
            rw [Finset.card_insert_of_notMem (fun h => haY (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hbY, hYc]; omega
          by_cases hea : e = a
          · subst hea
            exact ⟨b, hbYX, into_frontier M hub hX nwX h1.1⟩
          · set Y' := insert a (Y.erase b)
            have hY' : Y' ∈ frontier M T := into_frontier M hub hY nwY h2.1
            have hdiff : X \ Y' = (X \ Y).erase a := by
              ext x
              simp only [Y', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hx, hx2⟩
                push_neg at hx2
                refine ⟨hx2.1, hx, fun hy => ?_⟩
                exact (hx2.2 (fun hxb => hbX (hxb ▸ hx))) hy
              · rintro ⟨hxa, hx, hy⟩
                exact ⟨hx, by tauto⟩
            have hlt : (X \ Y').card < n := by
              rw [hdiff, Finset.card_erase_of_mem haXY, ← hn]
              have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, haXY⟩
              omega
            have heY' : e ∈ X \ Y' := by
              rw [hdiff]; exact Finset.mem_erase.mpr ⟨hea, he⟩
            obtain ⟨f, hf, hfF⟩ := ih _ hlt X hX Y' hY' rfl e heY'
            refine ⟨f, ?_, hfF⟩
            obtain ⟨hfY', hfX⟩ := Finset.mem_sdiff.mp hf
            simp only [Y', Finset.mem_insert, Finset.mem_erase] at hfY'
            rcases hfY' with rfl | ⟨_, hfY⟩
            · exact absurd haX hfX
            · exact Finset.mem_sdiff.mpr ⟨hfY, hfX⟩
      exact fun X hX Y hY e he => key _ X hX Y hY rfl e he
  · intro hall A B hAB hA hB h
    set T := A ∪ B
    have hq : M.q ≤ T.card := hA ▸ Finset.card_le_card (Finset.subset_union_left : A ⊆ T)
    have nwA : A ∈ nonwastefulSets M T := ⟨Finset.subset_union_left, by rw [hA]; exact (min_eq_left hq).symm⟩
    have nwB : B ∈ nonwastefulSets M T := ⟨Finset.subset_union_right, by rw [hB]; exact (min_eq_left hq).symm⟩
    have fA : A ∈ frontier M T := ⟨nwA, fun ⟨C, hC, hC'⟩ => hC'.2 (h C hC).1⟩
    have fB : B ∈ frontier M T := ⟨nwB, fun ⟨C, hC, hC'⟩ => hC'.2 (h C hC).2⟩
    obtain ⟨a, ha⟩ : (A \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [Finset.sdiff_eq_empty_iff_subset] at h0
      exact hAB (Finset.eq_of_subset_of_card_le h0 (by omega))
    obtain ⟨b, hb, h1, h2⟩ := symm_exch T (frontier M T) (hall T) fA fB ha
    refine ⟨a, ha, b, hb, ⟨dom M hub h1 A nwA, (h _ h1.1).1⟩,
      ⟨dom M hub h2 B nwB, (h _ h2.1).2⟩⟩
