-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.core_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:11:36.71583+00:00
-- url     : https://prove2.me/submissions/0711f57a-838c-4531-8e91-478d56e520d7

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm
import Theorems.hex_b4.hex_9e.Thm_WeightedThreeSetPacking_Main_theorem_4_8
import Theorems.hex_6f.hex_a4.Thm_WeightedThreeSetPacking_Main_lemma_4_10

open WeightedThreeSetPacking.Main
open HyperMatchDelay.Batching
open Classical

namespace CGAux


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


section Gen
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


end Gen

/-- One exchange step keeps a matching and strictly increases the potential. -/
theorem step_spec {E P X : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} (hP : IsMatching E P)
    (hXsub : X ⊆ E \ P) (hXm : IsMatching E X)
    (hlt : hyperWeight (fun F => w F ^ 2) (hyperNeighbors X P) <
        hyperWeight (fun F => w F ^ 2) X) :
    IsMatching E ((P \ hyperNeighbors X P) ∪ X) ∧ pot w P < pot w ((P \ hyperNeighbors X P) ∪ X) := by
  set Nb := hyperNeighbors X P with hNb
  have hNbP : Nb ⊆ P := Finset.filter_subset _ _
  have hXP : Disjoint (P \ Nb) X := by
    rw [Finset.disjoint_left]; intro F hF hFX
    exact (Finset.mem_sdiff.mp (hXsub hFX)).2 (Finset.mem_sdiff.mp hF).1
  refine ⟨⟨Finset.union_subset ((Finset.sdiff_subset).trans hP.1) hXm.1, ?_⟩, ?_⟩
  · intro F hF G hG hne
    simp only [Finset.mem_coe, Finset.mem_union] at hF hG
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
  · unfold pot hyperWeight weight at *
    rw [Finset.sum_union hXP]
    have := Finset.sum_sdiff hNbP (f := fun F => w F ^ 2)
    linarith

def LocalOptB (bound : ℕ) (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (P : Finset (Finset ℕ)) : Prop :=
  IsMatching E P ∧ ∀ X ⊆ E \ P, X.card ≤ bound → IsMatching E X →
    hyperWeight (fun F => w F ^ 2) X ≤ hyperWeight (fun F => w F ^ 2) (hyperNeighbors X P)

theorem squareSearch_localOpt {bound : ℕ} {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} :
    ∀ (fuel : ℕ) (P : Finset (Finset ℕ)), IsMatching E P →
      (E.powerset.filter (fun Q => pot w P < pot w Q)).card < fuel →
      LocalOptB bound E w (squareSearch bound E w fuel P) := by
  intro fuel
  induction fuel with
  | zero => intro P _ h; omega
  | succ fuel ih =>
    intro P hP hc
    simp only [squareSearch]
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
      obtain ⟨hP'm, hpot⟩ := step_spec hP hmemX hXm hlt
      apply ih _ hP'm
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.mp hc)
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(P \ hyperNeighbors X P) ∪ X, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP'm.1, hpot⟩
        · intro h; exact lt_irrefl _ (Finset.mem_filter.mp h).2
      · intro Q hQ
        rw [Finset.mem_filter] at hQ ⊢
        exact ⟨hQ.1, hpot.trans hQ.2⟩

theorem phaseOne_localOpt (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    LocalOptB (3 * s₀) E w (phaseOne E w) := by
  unfold phaseOne
  have hG := (hyperGreedy_spec E w).1
  apply squareSearch_localOpt _ _ hG
  calc (E.powerset.filter (fun Q => pot w (hyperGreedy E w) < pot w Q)).card
      < E.powerset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨hyperGreedy E w, Finset.mem_powerset.mpr hG.1,
          fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    _ = 2 ^ E.card := Finset.card_powerset E

theorem hyperSearch_matching {E : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} :
    ∀ (fuel : ℕ) (P : Finset (Finset ℕ)), IsMatching E P → IsMatching E (hyperSearch E w fuel P) := by
  intro fuel
  induction fuel with
  | zero => intro P hP; exact hP
  | succ fuel ih =>
    intro P hP
    simp only [hyperSearch]
    split
    · exact hP
    · next X h =>
      have hsat := List.find?_some h
      have hmemX := List.mem_of_find?_eq_some h
      rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_powerset] at hmemX
      simp only [decide_eq_true_eq] at hsat
      exact ih _ (step_spec hP hmemX hsat.2.1 hsat.2.2).1

theorem scaledBerman_matching (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    IsMatching E (scaledBerman E w) := by
  unfold scaledBerman
  split_ifs
  · exact ⟨Finset.empty_subset _, by simp⟩
  · dsimp only
    have key : ∀ (S P : Finset (Finset ℕ)), S ⊆ E → IsMatching S P → IsMatching E P :=
      fun S P hS h => ⟨h.1.trans hS, h.2⟩
    exact key _ _ (Finset.filter_subset _ _) (hyperSearch_matching _ _ (hyperGreedy_spec _ _).1)

end CGAux

namespace CGMain
open CGAux

variable {E : Finset (Finset ℕ)}

theorem sum_val (w : Finset ℕ → ℝ) (X : Finset {F // F ∈ E}) :
    ∑ u ∈ X, w u.1 = hyperWeight w (X.image Subtype.val) := by
  unfold hyperWeight weight
  rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]

theorem image_filter_val (S : Finset (Finset ℕ)) (hS : S ⊆ E) :
    ((Finset.univ : Finset {F // F ∈ E}).filter (fun u => u.1 ∈ S)).image Subtype.val = S := by
  ext F; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hF; exact ⟨⟨F, hS hF⟩, hF, rfl⟩

section
variable (D : Analysis {F // F ∈ E}) (hg : D.graph = familyGraph E)
include hg

theorem adj_iff (u v : {F // F ∈ E}) : D.graph.Adj u v ↔ u ≠ v ∧ ¬ Disjoint u.1 v.1 := by
  rw [hg]; rfl

theorem neighbors_image (X Y : Finset {F // F ∈ E}) :
    (neighbors D X Y).image Subtype.val = hyperNeighbors (X.image Subtype.val) (Y.image Subtype.val) := by
  ext F
  simp only [neighbors, hyperNeighbors, Finset.mem_image, Finset.mem_filter, adj_iff D hg]
  constructor
  · rintro ⟨y, ⟨hyY, hy⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, ?_⟩
    rcases hy with hy | ⟨x, hx, -, hd⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨x.1, ⟨x, hx, rfl⟩, fun h => hd h.symm⟩
  · rintro ⟨⟨y, hyY, rfl⟩, h⟩
    refine ⟨y, ⟨hyY, ?_⟩, rfl⟩
    rcases h with ⟨x, hx, hxy⟩ | ⟨H, ⟨x, hx, rfl⟩, hd⟩
    · exact Or.inl (Subtype.ext hxy ▸ hx)
    · by_cases hxy : x = y
      · exact Or.inl (hxy ▸ hx)
      · exact Or.inr ⟨x, hx, hxy, fun h => hd h.symm⟩

theorem matching_of_indep (X : Finset {F // F ∈ E}) (h : independent D X) :
    IsMatching E (X.image Subtype.val) := by
  refine ⟨fun F hF => ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hF; exact u.2
  · intro F hF G hG hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hF hG
    obtain ⟨u, hu, rfl⟩ := hF
    obtain ⟨v, hv, rfl⟩ := hG
    have huv : u ≠ v := fun h => hne (h ▸ rfl)
    have := h u hu v hv huv
    rw [adj_iff D hg] at this
    by_contra hd; exact this ⟨huv, hd⟩

theorem indep_of_matching (S : Finset (Finset ℕ)) (hS : IsMatching E S) :
    independent D ((Finset.univ : Finset {F // F ∈ E}).filter (fun u => u.1 ∈ S)) := by
  intro u hu v hv huv hadj
  rw [adj_iff D hg] at hadj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hadj.2 (disj_of_matching hS hu hv (fun h => huv (Subtype.ext h)))

end

end CGMain

namespace CGMain
open CGAux

/-- The repaired packing is independent. -/
theorem repaired_indep {E : Finset (Finset ℕ)} (D : Analysis {F // F ∈ E})
    (hg : D.graph = familyGraph E) (hA : independent D D.A) :
    independent D (repairedPacking D Subtype.val) := by
  have hPm := scaledBerman_matching (auxiliaryFamily D Subtype.val) (auxiliaryWeight D Subtype.val)
  set P := scaledBerman (auxiliaryFamily D Subtype.val) (auxiliaryWeight D Subtype.val) with hP
  have hrep : ∀ U ∈ P, representative D Subtype.val U ∈ repairCandidates D ∧
      groundUnion Subtype.val (representative D Subtype.val U) = U :=
    fun U hU => rep_spec D Subtype.val U (hPm.1 hU)
  have hsel : ∀ X, X ∈ selectedRepairs D Subtype.val ↔ ∃ U ∈ P, representative D Subtype.val U = X := by
    intro X; unfold selectedRepairs; rw [Finset.mem_image]
  have hcand : ∀ X ∈ selectedRepairs D Subtype.val, X ∈ repairCandidates D := by
    intro X hX; obtain ⟨U, hU, rfl⟩ := (hsel X).1 hX; exact (hrep U hU).1
  have hcandA : ∀ X ∈ selectedRepairs D Subtype.val, ∀ x ∈ X, x ∉ D.A := by
    intro X hX x hx
    have := hcand X hX
    unfold repairCandidates at this
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp this).1 hx)).2
  have hcrossdisj : ∀ X ∈ selectedRepairs D Subtype.val, ∀ Y ∈ selectedRepairs D Subtype.val,
      X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, Disjoint x.1 y.1 := by
    intro X hX Y hY hXY x hx y hy
    obtain ⟨U, hU, rfl⟩ := (hsel X).1 hX
    obtain ⟨U', hU', rfl⟩ := (hsel Y).1 hY
    have hUU : U ≠ U' := by rintro rfl; exact hXY rfl
    have hd := disj_of_matching hPm hU hU' hUU
    have h1 : x.1 ⊆ U := by
      rw [← (hrep U hU).2]; intro z hz; exact Finset.mem_biUnion.mpr ⟨x, hx, hz⟩
    have h2 : y.1 ⊆ U' := by
      rw [← (hrep U' hU').2]; intro z hz; exact Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
    exact hd.mono h1 h2
  have hmem : ∀ x, x ∈ repairedPacking D Subtype.val ↔
      (x ∈ D.A ∧ ∀ X ∈ selectedRepairs D Subtype.val, x ∉ neighbors D X D.A) ∨
      ∃ X ∈ selectedRepairs D Subtype.val, x ∈ X := by
    intro x
    unfold repairedPacking
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, id, not_exists, not_and]
  -- an entering set is not adjacent to a surviving A-member
  have hcross : ∀ a, (a ∈ D.A ∧ ∀ X ∈ selectedRepairs D Subtype.val, a ∉ neighbors D X D.A) →
      ∀ X ∈ selectedRepairs D Subtype.val, ∀ x ∈ X, ¬ D.graph.Adj a x := by
    intro a ⟨haA, hnot⟩ X hX x hx hadj
    apply hnot X hX
    simp only [neighbors, Finset.mem_filter]
    exact ⟨haA, Or.inr ⟨x, hx, hadj.symm⟩⟩
  intro u hu v hv huv hadj
  rw [hmem] at hu hv
  rcases hu with hu | ⟨X, hX, hxX⟩ <;> rcases hv with hv | ⟨Y, hY, hyY⟩
  · exact hA u hu.1 v hv.1 huv hadj
  · exact hcross u hu Y hY v hyY hadj
  · exact hcross v hv X hX u hxX hadj.symm
  · by_cases hXY : X = Y
    · subst hXY
      have := hcand X hX
      unfold repairCandidates at this
      exact (Finset.mem_filter.mp this).2.1 u hxX v hyY huv hadj
    · rw [adj_iff D hg] at hadj
      exact hadj.2 (hcrossdisj X hX Y hY hXY u hxX v hyY)

end CGMain

open CGAux CGMain in
theorem solution (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (hE : ∀ F ∈ E, F.Nonempty ∧ F.card ≤ 3) (hw : ∀ F ∈ E, 0 < w F) :
    HyperMatchDelay.Batching.IsMatching E (twoPhaseCore E w) ∧
    ∀ O, HyperMatchDelay.Batching.IsMatching E O →
      2 * hyperWeight w O ≤ (4 - c) * hyperWeight w (twoPhaseCore E w) := by
  set A := phaseOne E w with hAdef
  obtain ⟨hAm, hloc⟩ := phaseOne_localOpt E w
  rw [← hAdef] at hAm hloc
  set Dalg := familyAnalysis E w A with hDalg
  have hgalg : Dalg.graph = familyGraph E := rfl
  have hcore : twoPhaseCore E w = (repairedPacking Dalg Subtype.val).image Subtype.val := rfl
  have hAind : independent Dalg Dalg.A := indep_of_matching Dalg hgalg A hAm
  have hfeas : IsMatching E (twoPhaseCore E w) := by
    rw [hcore]; exact matching_of_indep Dalg hgalg _ (repaired_indep Dalg hgalg hAind)
  refine ⟨hfeas, fun O hOm => ?_⟩
  have hOE : O ⊆ E := hOm.1
  set OV := (Finset.univ : Finset {F // F ∈ E}).filter (fun u => u.1 ∈ O) with hOV
  let π : {F // F ∈ E} → {F // F ∈ E} := fun u =>
    if h : (neighbors Dalg {u} Dalg.A).Nonempty then
      Classical.choose (Finset.exists_max_image (neighbors Dalg {u} Dalg.A) (fun v => w v.1) h)
    else u
  let D : Analysis {F // F ∈ E} := { Dalg with O := OV, center := π }
  have hg : D.graph = familyGraph E := rfl
  have hDA : D.A = Dalg.A := rfl
  have hs0 : 1 ≤ 3 * s₀ := by
    have : 1 ≤ s₀ := by
      unfold s₀ layerExchangeRadius
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.mul_ne_zero (by positivity)
      apply Nat.ne_of_gt
      exact Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp⟩
    omega
  have hAimg : Dalg.A.image Subtype.val = A := image_filter_val A hAm.1
  have hOimg : OV.image Subtype.val = O := image_filter_val O hOE
  have hSL : SquareLocal D s₀ := by
    intro X hX hind hcard
    have hXm := matching_of_indep D hg X hind
    have hsub : X.image Subtype.val ⊆ E \ A := by
      intro F hF
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hF
      have := hX hu
      rw [Finset.mem_sdiff] at this
      refine Finset.mem_sdiff.mpr ⟨u.2, fun h => this.2 ?_⟩
      show u ∈ Finset.univ.filter _
      simp [h]
    have hc : (X.image Subtype.val).card ≤ 3 * s₀ := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard
    have := hloc _ hsub hc hXm
    have h1 := sum_val (E := E) (fun F => w F ^ 2) X
    have h2 := sum_val (E := E) (fun F => w F ^ 2) (neighbors D X D.A)
    rw [neighbors_image D hg, hDA, hAimg] at h2
    beta_reduce at h1 h2
    show ∑ u ∈ X, w u.1 ^ 2 ≤ ∑ u ∈ neighbors D X D.A, w u.1 ^ 2
    rw [h1, h2]
    exact this
  have hne : ∀ o ∈ OV, (neighbors Dalg {o} Dalg.A).Nonempty := by
    intro o _
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hoA : o.1 ∉ A := by
      intro h
      have : o ∈ neighbors Dalg {o} Dalg.A := by
        simp only [neighbors, Finset.mem_filter]
        refine ⟨?_, Or.inl (Finset.mem_singleton_self o)⟩
        show o ∈ Finset.univ.filter _
        simp [h]
      rw [hemp] at this; simp at this
    have hsub : ({o.1} : Finset (Finset ℕ)) ⊆ E \ A := by
      rw [Finset.singleton_subset_iff, Finset.mem_sdiff]; exact ⟨o.2, hoA⟩
    have hm1 : IsMatching E {o.1} :=
      ⟨Finset.singleton_subset_iff.mpr o.2, by simp⟩
    have := hloc {o.1} hsub (by simpa using hs0) hm1
    have himg : ({o} : Finset {F // F ∈ E}).image Subtype.val = {o.1} := by simp
    rw [← himg, ← hAimg, ← neighbors_image Dalg hgalg, hemp] at this
    simp [hyperWeight, weight] at this
    have := hw o.1 o.2
    nlinarith
  have hcenter : ∀ o ∈ D.O, D.center o ∈ neighbors D {o} D.A ∧
      ∀ v ∈ neighbors D {o} D.A, D.w v ≤ D.w (D.center o) := by
    intro o ho
    have h := hne o ho
    show π o ∈ neighbors Dalg {o} Dalg.A ∧ ∀ v ∈ neighbors Dalg {o} Dalg.A, w v.1 ≤ w (π o).1
    simp only [π, dif_pos h]
    exact Classical.choose_spec
      (Finset.exists_max_image (neighbors Dalg {o} Dalg.A) (fun v => w v.1) h)
  have hdeg : ∀ (S : Finset (Finset ℕ)), IsMatching E S → ∀ (u : {F // F ∈ E}),
      (neighbors D {u} ((Finset.univ : Finset {F // F ∈ E}).filter (fun v => v.1 ∈ S))).card ≤ 3 := by
    intro S hS u
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, neighbors_image D hg,
      image_filter_val S hS.1]
    refine le_trans (Finset.card_le_card ?_) (le_trans (count_le hS u.1) (hE u.1 u.2).2)
    intro F hF
    simp only [hyperNeighbors, Finset.mem_filter, Finset.image_singleton,
      Finset.mem_singleton, exists_eq_left] at hF ⊢
    refine ⟨hF.1, ?_⟩
    rcases hF.2 with h | h
    · subst h
      rw [Finset.disjoint_self_iff_empty]
      exact (hE _ u.2).1.ne_empty
    · exact fun hd => h hd.symm
  have hvalid : ValidAnalysis D := by
    refine ⟨fun v _ => hw v.1 v.2, indep_of_matching D hg A hAm, indep_of_matching D hg O hOm,
      fun o _ => hdeg A hAm o, fun v _ => hdeg O hOm v, hcenter⟩
  have hrepr : Represents D Subtype.val :=
    ⟨Subtype.val_injective, fun v => hE v.1 v.2, fun u v => adj_iff D hg u v⟩
  obtain ⟨h48, -⟩ := theorem_4_8 D hvalid hSL
  obtain ⟨-, h410⟩ := lemma_4_10 D hvalid Subtype.val hrepr
  have hmassA : mass D D.A = hyperWeight w A := by
    show ∑ u ∈ Dalg.A, w u.1 = _
    rw [sum_val, hAimg]
  have hmassO : mass D D.O = hyperWeight w O := by
    show ∑ u ∈ OV, w u.1 = _
    rw [sum_val, hOimg]
  have hmassR : mass D (repairedPacking D Subtype.val) = hyperWeight w (twoPhaseCore E w) := by
    show ∑ u ∈ repairedPacking Dalg Subtype.val, w u.1 = _
    rw [sum_val, hcore]
  have hact : actualGain D Subtype.val = hyperWeight w (twoPhaseCore E w) - hyperWeight w A := by
    unfold actualGain; rw [hmassR, hmassA]
  have hG0 : 0 ≤ residualTotal D := Finset.sum_nonneg (fun v _ => le_max_right _ _)
  rw [hmassO, hmassA] at h48
  rw [hact] at h410
  have ha : a = 5433 / 10000 := rfl
  have hc : c = 773 / 1250 := rfl
  rw [ha] at h48
  rw [hc] at h48 ⊢
  have hΔ : 0 ≤ hyperWeight w (twoPhaseCore E w) - hyperWeight w A := by linarith
  linarith
