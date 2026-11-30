-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:56:28.358117+00:00
-- url     : https://prove2.me/submissions/42b6697a-fb9b-458a-b170-ba7a2a70373a

import Definitions.hex_22.hex_4e.Def_WeightedThreeSetPacking_Main_Repairs
import Theorems.hex_1b.hex_a4.Thm_WeightedThreeSetPacking_Main_lemma_4_9

open WeightedThreeSetPacking.Main
open HyperMatchDelay.Batching
open Classical

namespace L410Aux

def LocalOpt (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : Prop :=
  IsMatching E P ∧ ∀ X ⊆ E \ P, X.card ≤ 9 → IsMatching E X →
    hyperWeight (fun F => w F ^ 2) X ≤ hyperWeight (fun F => w F ^ 2) (hyperNeighbors X P)

theorem disj_of_matching {E M : Finset (Finset ℕ)} (h : IsMatching E M) {F G : Finset ℕ}
    (hF : F ∈ M) (hG : G ∈ M) (hne : F ≠ G) : Disjoint F G :=
  h.2 (Finset.mem_coe.mpr hF) (Finset.mem_coe.mpr hG) hne

theorem matching_mono {E M M' : Finset (Finset ℕ)} (h : IsMatching E M) (hM : M' ⊆ M) :
    IsMatching E M' :=
  ⟨hM.trans h.1, h.2.subset (by exact_mod_cast hM)⟩

theorem count_le {M : Finset (Finset ℕ)} {E : Finset (Finset ℕ)} (hM : IsMatching E M)
    (p : Finset ℕ) : (M.filter (fun o => ¬ Disjoint p o)).card ≤ p.card := by
  apply Finset.card_le_card_of_forall_subsingleton (fun o x => x ∈ o)
  · intro o ho
    rw [Finset.mem_filter, Finset.not_disjoint_iff] at ho
    obtain ⟨x, hx1, hx2⟩ := ho.2
    exact ⟨x, hx1, hx2⟩
  · intro x _ o1 ho1 o2 ho2
    simp only [Finset.mem_filter] at ho1 ho2
    by_contra hne
    exact Finset.disjoint_left.mp (disj_of_matching hM ho1.1.1 ho2.1.1 hne) ho1.2 ho2.2

theorem sum_biUnion_le_of_nonneg {α ι : Type} [DecidableEq α] [DecidableEq ι] (S : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ i ∈ S, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ S.biUnion t, f x ≤ ∑ i ∈ S, ∑ x ∈ t i, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have ih' := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    have hn : ∀ x ∈ S.biUnion t ∪ t a, 0 ≤ f x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hf i (Finset.mem_insert_of_mem hi) x hxi
      · exact hf a (Finset.mem_insert_self _ _) x hx
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := S.biUnion t) (f := f)
    have hint : 0 ≤ ∑ x ∈ t a ∩ S.biUnion t, f x :=
      Finset.sum_nonneg (fun x hx => hf a (Finset.mem_insert_self _ _) x (Finset.mem_inter.mp hx).1)
    linarith

/-- Berman's charging bound for squared-weight local optima in families of sets of size ≤ 9. -/
theorem berman {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hE : ∀ F ∈ E, 0 < w F ∧ F.Nonempty ∧ F.card ≤ 9) {P : Finset (Finset ℕ)}
    (hP : LocalOpt E w P) {O : Finset (Finset ℕ)} (hO : IsMatching E O) :
    hyperWeight w O ≤ 5 * hyperWeight w P := by
  set N : Finset ℕ → Finset (Finset ℕ) := fun o => P.filter (fun F => ¬ Disjoint F o) with hN
  have hPE : P ⊆ E := hP.1.1
  have hwpos : ∀ F ∈ P, 0 < w F := fun F hF => (hE F (hPE hF)).1
  have hNne : ∀ o ∈ O, (N o).Nonempty := by
    intro o ho
    have hoE := hO.1 ho
    by_cases hoP : o ∈ P
    · refine ⟨o, Finset.mem_filter.mpr ⟨hoP, ?_⟩⟩
      rw [disjoint_self, Finset.bot_eq_empty]; exact (hE o hoE).2.1.ne_empty
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hX := hP.2 {o} (by
          intro x hx; rw [Finset.mem_singleton] at hx; subst hx
          exact Finset.mem_sdiff.mpr ⟨hoE, hoP⟩) (by simp)
        (matching_mono hO (by simpa using ho))
      have hNo : hyperNeighbors {o} P = ∅ := by
        unfold hyperNeighbors
        ext F
        simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left, Finset.notMem_empty,
          iff_false, not_and]
        intro hF h
        rcases h with h | h
        · exact hoP (h ▸ hF)
        · have : F ∈ N o := Finset.mem_filter.mpr ⟨hF, h⟩
          rw [hne] at this; simp at this
      rw [hNo] at hX
      simp [hyperWeight, weight] at hX
      have := (hE o hoE).1
      nlinarith
  set π : Finset ℕ → Finset ℕ := fun o =>
    if h : (N o).Nonempty then Classical.choose (Finset.exists_max_image (N o) w h) else ∅ with hπ
  have hπmem : ∀ o ∈ O, π o ∈ N o ∧ ∀ u ∈ N o, w u ≤ w (π o) := by
    intro o ho
    have h := hNne o ho
    have := Classical.choose_spec (Finset.exists_max_image (N o) w h)
    simp only [hπ, dif_pos h]
    exact this
  have hπP : ∀ o ∈ O, π o ∈ P := fun o ho => (Finset.mem_filter.mp (hπmem o ho).1).1
  -- per-claw inequality
  have hclaw : ∀ p ∈ P, 2 * ∑ o ∈ O.filter (fun o => π o = p), w o ≤
      w p + ∑ o ∈ O.filter (fun o => π o = p), hyperWeight w (N o) := by
    intro p hp
    set C := O.filter (fun o => π o = p) with hC
    set W := w p with hW
    have hWpos : 0 < W := hwpos p hp
    have hCO : C ⊆ O := Finset.filter_subset _ _
    have hpN : ∀ o ∈ C, p ∈ N o ∧ ∀ u ∈ N o, w u ≤ W := by
      intro o ho
      rw [hC, Finset.mem_filter] at ho
      have := hπmem o ho.1
      rw [ho.2] at this; exact this
    -- square bound
    have hsq : hyperWeight (fun F => w F ^ 2) C ≤
        W ^ 2 + ∑ o ∈ C, hyperWeight (fun F => w F ^ 2) ((N o).erase p) := by
      have hnn : 0 ≤ ∑ o ∈ C, hyperWeight (fun F => w F ^ 2) ((N o).erase p) :=
        Finset.sum_nonneg (fun o _ => Finset.sum_nonneg (fun F _ => sq_nonneg _))
      by_cases hpO : p ∈ O
      · have hCsub : C ⊆ {p} := by
          intro o ho
          rw [Finset.mem_singleton]
          by_contra hne
          have h1 := (Finset.mem_filter.mp (hpN o ho).1).2
          exact h1 (disj_of_matching hO hpO (hCO ho) (Ne.symm hne))
        have : hyperWeight (fun F => w F ^ 2) C ≤ W ^ 2 := by
          unfold hyperWeight weight
          calc ∑ F ∈ C, w F ^ 2 ≤ ∑ F ∈ ({p} : Finset (Finset ℕ)), w F ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hCsub (fun _ _ _ => sq_nonneg _)
            _ = W ^ 2 := by simp [hW]
        linarith
      · have hCEP : C ⊆ E \ P := by
          intro o ho
          refine Finset.mem_sdiff.mpr ⟨hO.1 (hCO ho), fun hoP => ?_⟩
          have h1 := (Finset.mem_filter.mp (hpN o ho).1).2
          by_cases hpo : p = o
          · exact hpO (hpo ▸ hCO ho)
          · exact h1 (disj_of_matching hP.1 hp hoP hpo)
        have hcard : C.card ≤ 9 := by
          refine le_trans (Finset.card_le_card ?_) (le_trans (count_le hO p) (hE p (hPE hp)).2.2)
          intro o ho
          refine Finset.mem_filter.mpr ⟨hCO ho, ?_⟩
          have h1 := (Finset.mem_filter.mp (hpN o ho).1).2
          exact h1
        have hloc := hP.2 C hCEP hcard (matching_mono hO hCO)
        have hsub : hyperNeighbors C P ⊆ insert p (C.biUnion (fun o => (N o).erase p)) := by
          intro F hF
          unfold hyperNeighbors at hF
          rw [Finset.mem_filter] at hF
          rw [Finset.mem_insert, Finset.mem_biUnion]
          rcases hF.2 with h | ⟨H, hH, h⟩
          · exact absurd hF.1 (Finset.mem_sdiff.mp (hCEP h)).2
          · by_cases hFp : F = p
            · exact Or.inl hFp
            · exact Or.inr ⟨H, hH, Finset.mem_erase.mpr ⟨hFp, Finset.mem_filter.mpr ⟨hF.1, h⟩⟩⟩
        unfold hyperWeight weight at hloc ⊢
        refine le_trans hloc (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => sq_nonneg _)) ?_)
        have hins : ∀ (T : Finset (Finset ℕ)), ∑ F ∈ insert p T, w F ^ 2 ≤
            W ^ 2 + ∑ F ∈ T, w F ^ 2 := by
          intro T
          by_cases h : p ∈ T
          · rw [Finset.insert_eq_of_mem h]; nlinarith [sq_nonneg W]
          · rw [Finset.sum_insert h]
        refine le_trans (hins _) ?_
        have := sum_biUnion_le_of_nonneg C (fun o => (N o).erase p) (fun F => w F ^ 2)
          (fun _ _ _ _ => sq_nonneg _)
        linarith
    have h1 : ∑ o ∈ C, 2 * W * w o ≤ ∑ o ∈ C, (w o ^ 2 + W ^ 2) :=
      Finset.sum_le_sum (fun o _ => by nlinarith [sq_nonneg (w o - W)])
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have h2 : ∀ o ∈ C, hyperWeight (fun F => w F ^ 2) ((N o).erase p) ≤
        W * hyperWeight w ((N o).erase p) := by
      intro o ho
      unfold hyperWeight weight
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u hu
      have hu' := Finset.mem_of_mem_erase hu
      have hle := (hpN o ho).2 u hu'
      have hpos := hwpos u (Finset.mem_filter.mp hu').1
      nlinarith
    have h3 : ∀ o ∈ C, hyperWeight w (N o) = W + hyperWeight w ((N o).erase p) := by
      intro o ho
      unfold hyperWeight weight
      rw [Finset.add_sum_erase _ _ (hpN o ho).1]
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h4 := Finset.sum_le_sum h2
    rw [← Finset.mul_sum] at h4
    have h5 : W * (2 * ∑ o ∈ C, w o) ≤ W * (W + (↑C.card * W + ∑ o ∈ C, hyperWeight w ((N o).erase p))) := by
      have e1 : W * (2 * ∑ o ∈ C, w o) = 2 * W * ∑ o ∈ C, w o := by ring
      simp only [hyperWeight, weight] at hsq h4 ⊢
      have e2 : W * (W + (↑C.card * W + ∑ o ∈ C, ∑ e ∈ (N o).erase p, w e)) =
          W ^ 2 + ↑C.card * W ^ 2 + W * ∑ o ∈ C, ∑ e ∈ (N o).erase p, w e := by ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left h5 hWpos
  -- global summation
  have hsum1 : 2 * hyperWeight w O ≤ hyperWeight w P + ∑ o ∈ O, hyperWeight w (N o) := by
    unfold hyperWeight weight
    rw [← Finset.sum_fiberwise_of_maps_to hπP (f := w),
      ← Finset.sum_fiberwise_of_maps_to hπP (f := fun o => ∑ F ∈ N o, w F), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have := hclaw p hp
    unfold hyperWeight weight at this
    exact this
  have hsum2 : ∑ o ∈ O, hyperWeight w (N o) ≤ 9 * hyperWeight w P := by
    unfold hyperWeight weight
    have : ∑ o ∈ O, ∑ F ∈ N o, w F = ∑ F ∈ P, ((O.filter (fun o => ¬ Disjoint F o)).card : ℝ) * w F := by
      simp only [hN, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro F _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    have hc : ((O.filter (fun o => ¬ Disjoint F o)).card : ℝ) ≤ 9 := by
      exact_mod_cast le_trans (count_le hO F) (hE F (hPE hF)).2.2
    have := hwpos F hF
    nlinarith
  linarith


theorem greedy_foldl {E : Finset (Finset ℕ)} : ∀ (l : List (Finset ℕ)) (M : Finset (Finset ℕ)),
    (∀ e ∈ l, e ∈ E) → IsMatching E M →
    IsMatching E (l.foldl greedyStep M) ∧ M ⊆ l.foldl greedyStep M := by
  intro l
  induction l with
  | nil => intro M _ hM; exact ⟨hM, le_rfl⟩
  | cons e l ih =>
    intro M hl hM
    simp only [List.foldl_cons]
    have hstep : IsMatching E (greedyStep M e) ∧ M ⊆ greedyStep M e := by
      unfold greedyStep
      split_ifs with h
      · refine ⟨⟨Finset.insert_subset (hl e (List.mem_cons_self ..)) hM.1, ?_⟩,
          Finset.subset_insert _ _⟩
        rw [Finset.coe_insert]
        exact hM.2.insert (fun j hj _ => h j hj)
      · exact ⟨hM, le_rfl⟩
    obtain ⟨h1, h2⟩ := ih (greedyStep M e) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hstep.1
    exact ⟨h1, hstep.2.trans h2⟩

theorem hyperGreedy_spec (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    IsMatching E (hyperGreedy E w) ∧ (E.Nonempty → (hyperGreedy E w).Nonempty) := by
  unfold hyperGreedy
  set l := E.toList.mergeSort (fun F H => decide (w H < w F ∨
    (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H))) with hl
  have hlE : ∀ e ∈ l, e ∈ E := by
    intro e he; rw [hl, List.mem_mergeSort, Finset.mem_toList] at he; exact he
  have hemp : IsMatching E (∅ : Finset (Finset ℕ)) := ⟨Finset.empty_subset _, by simp⟩
  refine ⟨(greedy_foldl l ∅ hlE hemp).1, ?_⟩
  intro hne
  obtain ⟨e, he⟩ := hne
  have hel : e ∈ l := by rw [hl, List.mem_mergeSort, Finset.mem_toList]; exact he
  cases hlc : l with
  | nil => rw [hlc] at hel; simp at hel
  | cons x xs =>
    rw [List.foldl_cons]
    have hx : x ∈ E := hlE x (by rw [hlc]; exact List.mem_cons_self ..)
    have h1 : greedyStep ∅ x = {x} := by unfold greedyStep; simp
    rw [h1]
    have := (greedy_foldl xs {x} (fun y hy => hlE y (by rw [hlc]; exact List.mem_cons_of_mem _ hy))
      ⟨by simpa using hx, by simp⟩).2
    exact ⟨x, this (Finset.mem_singleton_self x)⟩

def pot (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : ℝ := hyperWeight (fun F => w F ^ 2) P

theorem search_localOpt {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} :
    ∀ (fuel : ℕ) (P : Finset (Finset ℕ)), IsMatching E P →
      (E.powerset.filter (fun Q => pot w P < pot w Q)).card < fuel →
      LocalOpt E w (hyperSearch E w fuel P) := by
  intro fuel
  induction fuel with
  | zero => intro P _ h; omega
  | succ fuel ih =>
    intro P hP hc
    simp only [hyperSearch]
    split
    · next h =>
      refine ⟨hP, ?_⟩
      intro X hX hcard hXm
      rw [List.find?_eq_none] at h
      have hmem : X ∈ ((E \ P).powerset.toList.mergeSort
          (fun X Y => decide (Encodable.encode X ≤ Encodable.encode Y))) := by
        rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_powerset]; exact hX
      have := h X hmem
      simp only [decide_eq_true_eq, not_and, not_lt] at this
      exact this hcard hXm
    · next X h =>
      have hsat := List.find?_some h
      have hmemX := List.mem_of_find?_eq_some h
      rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_powerset] at hmemX
      simp only [decide_eq_true_eq] at hsat
      obtain ⟨_, hXm, hlt⟩ := hsat
      set Nb := hyperNeighbors X P with hNb
      have hNbP : Nb ⊆ P := Finset.filter_subset _ _
      have hXP : Disjoint (P \ Nb) X := by
        rw [Finset.disjoint_left]; intro F hF hFX
        exact (Finset.mem_sdiff.mp (hmemX hFX)).2 (Finset.mem_sdiff.mp hF).1
      set P' := (P \ Nb) ∪ X with hP'
      have hP'm : IsMatching E P' := by
        refine ⟨Finset.union_subset ((Finset.sdiff_subset).trans hP.1) hXm.1, ?_⟩
        intro F hF G hG hne
        simp only [Finset.mem_coe, hP', Finset.mem_union] at hF hG
        have key : ∀ F ∈ P \ Nb, ∀ G ∈ X, Disjoint F G := by
          intro F hF G hG
          by_contra hd
          apply (Finset.mem_sdiff.mp hF).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hF).1, Or.inr ⟨G, hG, hd⟩⟩
        rcases hF with hF | hF <;> rcases hG with hG | hG
        · exact disj_of_matching hP (Finset.mem_sdiff.mp hF).1 (Finset.mem_sdiff.mp hG).1 hne
        · exact key F hF G hG
        · exact (key G hG F hF).symm
        · exact disj_of_matching hXm hF hG hne
      have hpot : pot w P < pot w P' := by
        unfold pot hyperWeight weight at *
        rw [hP', Finset.sum_union hXP]
        have := Finset.sum_sdiff hNbP (f := fun F => w F ^ 2)
        linarith
      apply ih P' hP'm
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.mp hc)
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨P', ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP'm.1, hpot⟩
        · intro h; exact lt_irrefl _ (Finset.mem_filter.mp h).2
      · intro Q hQ
        rw [Finset.mem_filter] at hQ ⊢
        exact ⟨hQ.1, hpot.trans hQ.2⟩

theorem scaled_bound {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hE : ∀ F ∈ E, 0 < w F ∧ F.Nonempty ∧ F.card ≤ 9) :
    IsMatching E (scaledBerman E w) ∧
      ∀ O, IsMatching E O → hyperWeight w O ≤ 11 / 2 * hyperWeight w (scaledBerman E w) := by
  by_cases hE0 : E = ∅
  · have h0 : scaledBerman E w = ∅ := by unfold scaledBerman; rw [if_pos hE0]
    rw [h0]
    refine ⟨⟨Finset.empty_subset _, by simp⟩, ?_⟩
    intro O hO
    have : O = ∅ := Finset.subset_empty.mp (hE0 ▸ hO.1)
    subst this; simp [hyperWeight, weight]
  have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
  unfold scaledBerman
  rw [if_neg hE0]
  dsimp only
  set G := hyperGreedy E w with hG
  obtain ⟨hGm, hGne⟩ := hyperGreedy_spec E w
  rw [← hG] at hGm hGne
  have hwG : 0 < hyperWeight w G := by
    obtain ⟨F, hF⟩ := hGne hEne
    unfold hyperWeight weight
    exact Finset.sum_pos (fun F hF => (hE F (hGm.1 hF)).1) ⟨F, hF⟩
  set sc := (11 * (E.card : ℝ)) / hyperWeight w G with hsc
  have hscpos : 0 < sc := by
    rw [hsc]; apply div_pos _ hwG
    have : (0 : ℝ) < E.card := by exact_mod_cast hEne.card_pos
    linarith
  have hscG : sc * hyperWeight w G = 11 * E.card := by
    rw [hsc]; field_simp
  set w' : Finset ℕ → ℝ := fun F => (⌊sc * w F⌋ : ℝ) with hw'
  set S := E.filter (fun F => 0 < w' F) with hS
  have hSE : S ⊆ E := Finset.filter_subset _ _
  have hSprop : ∀ F ∈ S, 0 < w' F ∧ F.Nonempty ∧ F.card ≤ 9 := by
    intro F hF
    rw [hS, Finset.mem_filter] at hF
    exact ⟨hF.2, (hE F hF.1).2⟩
  set P0 := hyperGreedy S w' with hP0
  have hP0m : IsMatching S P0 := (hyperGreedy_spec S w').1
  set P := hyperSearch S w' (2 ^ S.card) P0 with hP
  have hPloc : LocalOpt S w' P := by
    apply search_localOpt _ P0 hP0m
    rw [← Finset.card_powerset]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨P0, Finset.mem_powerset.mpr hP0m.1, ?_⟩
    intro h; exact lt_irrefl _ (Finset.mem_filter.mp h).2
  have hPm : IsMatching E P := ⟨hPloc.1.1.trans hSE, hPloc.1.2⟩
  refine ⟨hPm, ?_⟩
  -- maximum matching
  have hmatch0 : (∅ : Finset (Finset ℕ)) ∈ E.powerset.filter (fun M => IsMatching E M) :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.empty_subset _, by simp⟩
  obtain ⟨Ost, hOst, hmax⟩ := Finset.exists_max_image (E.powerset.filter (fun M => IsMatching E M))
    (hyperWeight w) ⟨_, hmatch0⟩
  have hOstm : IsMatching E Ost := (Finset.mem_filter.mp hOst).2
  have hmax' : ∀ O, IsMatching E O → hyperWeight w O ≤ hyperWeight w Ost := by
    intro O hO
    exact hmax O (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hO.1, hO⟩)
  -- Berman on S
  set O' := Ost.filter (fun F => F ∈ S) with hO'
  have hO'm : IsMatching S O' := by
    refine ⟨fun F hF => (Finset.mem_filter.mp hF).2, ?_⟩
    exact hOstm.2.subset (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hber := berman hSprop hPloc hO'm
  have hfl : sc * hyperWeight w Ost ≤ hyperWeight w' O' + Ost.card := by
    unfold hyperWeight weight
    rw [Finset.mul_sum, hO', Finset.sum_filter]
    have : ∀ F ∈ Ost, sc * w F ≤ (if F ∈ S then w' F else 0) + 1 := by
      intro F _
      have h1 : sc * w F < w' F + 1 := Int.lt_floor_add_one _
      split_ifs with hFS
      · linarith
      · have : ¬ 0 < w' F := by
          intro h; apply hFS; rw [hS, Finset.mem_filter]; exact ⟨hOstm.1 (by assumption), h⟩
        linarith [not_lt.mp this]
    calc ∑ F ∈ Ost, sc * w F ≤ ∑ F ∈ Ost, ((if F ∈ S then w' F else 0) + 1) :=
          Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hPfl : hyperWeight w' P ≤ sc * hyperWeight w P := by
    unfold hyperWeight weight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun F _ => Int.floor_le _)
  have hcard : (Ost.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card hOstm.1
  have hGO : hyperWeight w G ≤ hyperWeight w Ost := hmax' G hGm
  have key : sc * (10 * hyperWeight w Ost) ≤ sc * (55 * hyperWeight w P) := by
    have := mul_le_mul_of_nonneg_left hGO hscpos.le
    nlinarith
  have := le_of_mul_le_mul_left key hscpos
  intro O hO
  have := hmax' O hO
  linarith

theorem foldl_max_ge {α : Type} (f : α → ℝ) (l : List α) :
    ∀ b : ℝ, b ≤ l.foldl (fun best P => max best (f P)) b ∧
      ∀ P ∈ l, f P ≤ l.foldl (fun best P => max best (f P)) b := by
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b (f x))
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact le_trans (le_max_right _ _) h1
    · exact h2 P hP

theorem foldl_best {α : Type} (g : α → ℝ) (l : List α) :
    ∀ b : α, (g b ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (∀ X ∈ l, g X ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (l.foldl (fun best X => if g best < g X then X else best) b = b ∨
        l.foldl (fun best X => if g best < g X then X else best) b ∈ l) := by
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    set b' := if g b < g x then x else b with hb'
    obtain ⟨h1, h2, h3⟩ := ih b'
    simp only [List.foldl_cons]
    have hbb' : g b ≤ g b' ∧ g x ≤ g b' := by
      rw [hb']; split_ifs with h
      · exact ⟨h.le, le_rfl⟩
      · exact ⟨le_rfl, not_lt.mp h⟩
    refine ⟨le_trans hbb'.1 h1, ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX
      · exact le_trans hbb'.2 h1
      · exact h2 X hX
    · rcases h3 with h3 | h3
      · rw [h3, hb']; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h3)


theorem foldl_max_le {α : Type} (f : α → ℝ) (B : ℝ) (l : List α) :
    ∀ b : ℝ, b ≤ B → (∀ P ∈ l, f P ≤ B) → l.foldl (fun best P => max best (f P)) b ≤ B := by
  induction l with
  | nil => intro b hb _; simpa using hb
  | cons x xs ih =>
    intro b hb hl
    exact ih _ (max_le hb (hl x (List.mem_cons_self ..)))
      (fun P hP => hl P (List.mem_cons_of_mem _ hP))

variable {V : Type} [Fintype V] [DecidableEq V]

theorem gain_empty (D : Analysis V) : gain D ∅ = 0 := by
  unfold gain mass neighbors; simp

theorem rep_spec (D : Analysis V) (sets : V → Finset ℕ) (U : Finset ℕ)
    (hU : U ∈ auxiliaryFamily D sets) :
    representative D sets U ∈ repairCandidates D ∧ groundUnion sets (representative D sets U) = U := by
  unfold auxiliaryFamily at hU
  obtain ⟨X0, hX0, hX0U⟩ := Finset.mem_image.mp hU
  unfold representative
  set l := ((repairCandidates D).toList.filter fun X => groundUnion sets X = U).mergeSort
    (fun X Y => decide (Encodable.encode (X.image sets) ≤ Encodable.encode (Y.image sets))) with hl
  have hX0l : X0 ∈ l := by
    rw [hl, List.mem_mergeSort, List.mem_filter]
    exact ⟨Finset.mem_toList.mpr hX0, by simpa using hX0U⟩
  obtain ⟨_, h2, h3⟩ := foldl_best (gain D) l ∅
  have hg := h2 X0 hX0l
  have hpos : 0 < gain D X0 := by
    unfold repairCandidates at hX0; exact (Finset.mem_filter.mp hX0).2.2.2.2
  rcases h3 with h3 | h3
  · rw [h3, gain_empty] at hg; linarith
  · rw [hl, List.mem_mergeSort, List.mem_filter] at h3
    exact ⟨Finset.mem_toList.mp h3.1, by simpa using h3.2⟩

theorem aux_props (D : Analysis V) (sets : V → Finset ℕ) (hsets : Represents D sets) :
    ∀ U ∈ auxiliaryFamily D sets, 0 < auxiliaryWeight D sets U ∧ U.Nonempty ∧ U.card ≤ 9 := by
  intro U hU
  obtain ⟨hc, hgu⟩ := rep_spec D sets U hU
  unfold repairCandidates at hc
  rw [Finset.mem_filter] at hc
  obtain ⟨_, _, h1, h3, hpos⟩ := hc
  refine ⟨hpos, ?_, ?_⟩
  · rw [← hgu]
    obtain ⟨x, hx⟩ : (representative D sets U).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨y, hy⟩ := (hsets.2.1 x).1
    exact ⟨y, Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩
  · rw [← hgu]
    unfold groundUnion
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ x ∈ representative D sets U, (sets x).card ≤ ∑ _x ∈ representative D sets U, 3 :=
          Finset.sum_le_sum (fun x _ => (hsets.2.1 x).2)
      _ = 3 * (representative D sets U).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 9 := by omega

end L410Aux

open L410Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (sets : V → Finset ℕ) (hsets : Represents D sets) :
    declaredGain D sets ≤ actualGain D sets ∧
      residualTotal D ≤ (11/2 : ℝ) * actualGain D sets := by
  set E := auxiliaryFamily D sets with hE
  set w := auxiliaryWeight D sets with hw
  have hEprop := aux_props D sets hsets
  obtain ⟨hPm, hbound⟩ := scaled_bound hEprop
  set P := scaledBerman E w with hP
  have hrep : ∀ U ∈ P, representative D sets U ∈ repairCandidates D ∧
      groundUnion sets (representative D sets U) = U := fun U hU => rep_spec D sets U (hPm.1 hU)
  have hinj : Set.InjOn (representative D sets) (P : Set (Finset ℕ)) := by
    intro U hU U' hU' h
    rw [← (hrep U hU).2, ← (hrep U' hU').2, h]
  have hdecl : declaredGain D sets = hyperWeight w P := by
    unfold declaredGain selectedRepairs hyperWeight weight
    rw [← hP, Finset.sum_image hinj]
    rfl
  -- auxOpt bound
  have hopt : auxiliaryOptimum D sets ≤ 11 / 2 * hyperWeight w P := by
    unfold auxiliaryOptimum
    have hnn : 0 ≤ hyperWeight w P := by
      unfold hyperWeight weight
      exact Finset.sum_nonneg (fun U hU => (hEprop U (hPm.1 hU)).1.le)
    apply foldl_max_le _ _ _ 0 (by linarith)
    intro O hO
    rw [List.mem_filter] at hO
    exact hbound O (by simpa using hO.2)
  -- declared ≤ actual
  set Ssel := selectedRepairs D sets with hSsel
  have hSselP : Ssel = P.image (representative D sets) := by rw [hSsel]; rfl
  have hcand : ∀ X ∈ Ssel, X ∈ repairCandidates D := by
    intro X hX; rw [hSselP, Finset.mem_image] at hX
    obtain ⟨U, hU, rfl⟩ := hX; exact (hrep U hU).1
  have hcandA : ∀ X ∈ Ssel, ∀ x ∈ X, x ∉ D.A := by
    intro X hX x hx
    have := hcand X hX
    unfold repairCandidates at this
    have := Finset.mem_powerset.mp (Finset.mem_filter.mp this).1 hx
    exact (Finset.mem_sdiff.mp this).2
  have hpd : (Ssel : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    rw [Finset.mem_coe, hSselP, Finset.mem_image] at hX hY
    obtain ⟨U, hU, rfl⟩ := hX
    obtain ⟨U', hU', rfl⟩ := hY
    have hUU : U ≠ U' := by rintro rfl; exact hXY rfl
    have hd := disj_of_matching hPm hU hU' hUU
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy⟩ := (hsets.2.1 x).1
    have h1 : y ∈ U := by
      rw [← (hrep U hU).2]; exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
    have h2 : y ∈ U' := by
      rw [← (hrep U' hU').2]; exact Finset.mem_biUnion.mpr ⟨x, hx', hy⟩
    exact Finset.disjoint_left.mp hd h1 h2
  set R := Ssel.biUnion (fun X => neighbors D X D.A) with hR
  set Ent := Ssel.biUnion id with hEnt
  have hRA : R ⊆ D.A := by
    intro y hy
    obtain ⟨X, _, hy⟩ := Finset.mem_biUnion.mp hy
    unfold neighbors at hy; exact (Finset.mem_filter.mp hy).1
  have hdisj : Disjoint (D.A \ R) Ent := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨X, hX, hyX⟩ := Finset.mem_biUnion.mp hy'
    exact hcandA X hX y hyX (Finset.mem_sdiff.mp hy).1
  have hwA : ∀ y ∈ D.A, 0 ≤ D.w y := fun y hy => (hvalid.1 y (Finset.mem_union_left _ hy)).le
  have hrepaired : repairedPacking D sets = (D.A \ R) ∪ Ent := by
    unfold repairedPacking; rfl
  have hact : actualGain D sets = (∑ X ∈ Ssel, mass D X) - mass D R := by
    unfold actualGain
    rw [hrepaired]
    unfold mass
    rw [Finset.sum_union hdisj, hEnt, Finset.sum_biUnion hpd]
    have := Finset.sum_sdiff hRA (f := D.w)
    simp only [id] at *
    linarith
  have hRle : mass D R ≤ ∑ X ∈ Ssel, mass D (neighbors D X D.A) := by
    unfold mass
    apply sum_biUnion_le_of_nonneg
    intro X _ y hy
    unfold neighbors at hy; exact hwA y (Finset.mem_filter.mp hy).1
  have hdg : declaredGain D sets ≤ actualGain D sets := by
    rw [hact]
    unfold declaredGain gain
    rw [← hSsel, Finset.sum_sub_distrib]
    linarith
  refine ⟨hdg, ?_⟩
  have h49 := WeightedThreeSetPacking.Main.lemma_4_9 D hvalid sets hsets
  rw [hdecl] at hdg
  linarith
