-- Prove2me | solution 1 for TwoOptAllExp.TSP.corollary_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:31:57.204506+00:00
-- url     : https://prove2.me/submissions/f983ff74-8a5d-4b36-b1f5-3b198e7e6bdf

import Mathlib
import Theorems.hex_43.hex_47.Thm_TwoOptAllExp_TSP_states_determine_tour
import Theorems.hex_85.hex_5e.Thm_TwoOptAllExp_TSP_lemma_11
import Theorems.hex_50.hex_af.Thm_TwoOptAllExp_TSP_lemma_12
import Theorems.hex_2a.hex_75.Thm_TwoOptAllExp_TSP_completion_restriction
import Theorems.hex_c8.hex_05.Thm_TwoOptAllExp_TSP_abs_maximal
import Theorems.hex_a3.hex_02.Thm_TwoOptAllExp_TSP_abs_canonical
import Theorems.hex_9f.hex_b6.Thm_TwoOptAllExp_TSP_length_P
import Definitions.hex_6d.hex_ca.Def_TwoOptAllExp_TSP_Canonical

namespace TwoOptAllExp.TSP

/-- The all-zero assignment is a valid assignment. -/
theorem c14_zero_valid (n : ℕ) : IsAssignment n zeroS ∧ ValidStates n zeroS := by
  refine ⟨fun v => ⟨fun _ => ?_, fun _ => rfl⟩, fun i _ _ => ?_⟩
  · cases v <;> simp [zeroS, Var.numValues]
  · simp [zeroS]

/-- Bridge: for tours of `G_n`, an improving move is exactly an abstract step of their states. -/
theorem c14_improving_iff (n : ℕ) (hn : 1 ≤ n) (τ σ : (space n).Sol) :
    (space n).IsImprovingMove τ σ ↔ AStep n (statesOf n τ.1) (statesOf n σ.1) := by
  obtain ⟨hSD1, hSD2, -⟩ := states_determine_tour n hn
  obtain ⟨hL1, hL2, hL3⟩ := lemma_11 n hn
  obtain ⟨hτa, hτe⟩ := hSD1 τ.1 τ.2
  obtain ⟨hσa, hσe⟩ := hSD1 σ.1 σ.2
  have hτv : ValidStates n (statesOf n τ.1) := (hL1 _ hτa).1 (by rw [hτe]; exact τ.2)
  have hσv : ValidStates n (statesOf n σ.1) := (hL1 _ hσa).1 (by rw [hσe]; exact σ.2)
  constructor
  · intro h
    have hsw : IsKSwap 2 τ.1 σ.1 := h.1
    have hne : τ.1 ≠ σ.1 := by
      intro heq
      have := h.2
      simp only [SearchSpace.gain, space, tspSpace, if_true] at this
      rw [heq] at this
      simp at this
    obtain ⟨v, hv, huniq⟩ := hL2 τ.1 σ.1 τ.2 σ.2 hne hsw
    have hw : ∀ w, w ≠ v → statesOf n τ.1 w = statesOf n σ.1 w := by
      intro w hw
      by_contra hc
      exact hw (huniq w hc)
    have hexc := (hL3 _ _ v hτa hσa hτv hσv hv hw).1 (by rw [hτe, hσe]; exact hsw)
    have hT := (lemma_12 n hn τ σ h.1 v hv hw).1 h
    refine ⟨hσa, hσv, v, fun w hw' => (hw w hw').symm, hv, ?_, hT⟩
    simpa [exceptionPairs] using hexc
  · rintro ⟨-, -, v, hw, hv, hexc, hT⟩
    have hw' : ∀ w, w ≠ v → statesOf n τ.1 w = statesOf n σ.1 w := fun w h => (hw w h).symm
    have hsw := (hL3 _ _ v hτa hσa hτv hσv hv hw').2 (by simpa [exceptionPairs] using hexc)
    rw [hτe, hσe] at hsw
    exact (lemma_12 n hn τ σ hsw v hv hw').2 hT

/-- The solution of `space n` given by a valid assignment. -/
def c14_sol (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s ∧ ValidStates n s) :
    (space n).Sol :=
  ⟨tourOf n s, ((lemma_11 n hn).1 s hs.1).2 hs.2⟩

theorem c14_statesOf_sol (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ)
    (hs : IsAssignment n s ∧ ValidStates n s) :
    statesOf n (c14_sol n hn s hs).1 = s :=
  (states_determine_tour n hn).2.1 s hs.1 hs.2

/-- `AStep` preserves being a valid assignment. -/
theorem c14_astep_valid {n : ℕ} {s s' : Var → ℕ} (h : AStep n s s') :
    IsAssignment n s' ∧ ValidStates n s' := ⟨h.1, h.2.1⟩

theorem c14_tau0 (n : ℕ) (hn : 1 ≤ n) : tau0 n = tourOf n zeroS := by
  obtain ⟨hSD1, -, hSD3⟩ := states_determine_tour n hn
  have ht := (completion_restriction n hn).1
  have h1 := (hSD1 _ ht).2
  have h2 : statesOf n (tau0 n) = zeroS := funext hSD3
  rw [h2] at h1
  exact h1.symm

theorem c14_measure (n : ℕ) (hn : 1 ≤ n) (s s' : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) (h : AStep n s s') :
    edgeSetWeight (weight n) (tourOf n s') < edgeSetWeight (weight n) (tourOf n s) := by
  have hi := (c14_improving_iff n hn (c14_sol n hn s ⟨hs, hv⟩) (c14_sol n hn s' (c14_astep_valid h))).2
    (by rw [c14_statesOf_sol, c14_statesOf_sol]; exact h)
  have := hi.2
  simp only [SearchSpace.gain, space, tspSpace, if_true, c14_sol] at this
  omega

/-- Counting the `E^4` changes: a rearrangement of `P` has the length of `P`. -/
theorem c14_length_of_rearr {P L : List Label} (h : IsRearrangement P L) : L.length = P.length := by
  obtain ⟨h1, h2⟩ := h
  have hperm : (L.filter (fun l => !l.isOrdinary)).Perm (P.filter (fun l => !l.isOrdinary)) := by
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a.isOrdinary = true
    · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem] <;> simp [ha]
    · have hE : ∃ i, a = .E i 4 := by
        cases a with
        | E i j =>
          rcases j with _ | _ | _ | _ | _ | j <;> simp_all [Label.isOrdinary]
        | _ => simp_all [Label.isOrdinary]
      obtain ⟨i, rfl⟩ := hE
      have hc := congrArg (List.count (Label.E i 4)) (h2 i)
      have hT : Label.isTriple i (Label.E i 4) = true := by simp [Label.isTriple]
      rw [List.count_filter hT, List.count_filter hT] at hc
      rw [List.count_filter (by simp [Label.isOrdinary]), List.count_filter (by simp [Label.isOrdinary])]
      exact hc
  have hL := List.length_eq_length_filter_add (l := L) (f := Label.isOrdinary)
  have hP := List.length_eq_length_filter_add (l := P) (f := Label.isOrdinary)
  rw [hL, hP, h1, hperm.length_eq]


/-- Corollary 14 (milestone statement). -/
theorem corollary_14_proof (n : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → (space n).Sol, (t 0).1 = tau0 n ∧ (space n).IsMaximalSeq (P n).length t ∧
      HasLabels n (P n).length t (P n)) ∧
    ∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (t 0).1 = tau0 n → (space n).IsMaximalSeq ℓ t →
      (∃ L : List Label, HasLabels n ℓ t L ∧ IsRearrangement (P n) L) ∧
        (n = 1 → ℓ = 3) ∧ (2 ≤ n → ℓ = 9 * 2 ^ (n - 1) - 7) := by
  constructor
  · obtain ⟨f, hf0, hfs, hfmax⟩ := abs_canonical n hn
    set len := (P n).length with hlen
    have hval : ∀ j, j ≤ len → IsAssignment n (f j) ∧ ValidStates n (f j) := by
      intro j hj
      induction j with
      | zero => rw [hf0]; exact c14_zero_valid n
      | succ j ih => exact c14_astep_valid (hfs j (by omega)).1
    let t : ℕ → (space n).Sol := fun j => c14_sol n hn (f (min j len)) (hval _ (min_le_right _ _))
    have ht : ∀ j, statesOf n (t j).1 = f (min j len) := fun j => c14_statesOf_sol n hn _ _
    refine ⟨t, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · show tourOf n (f (min 0 len)) = tau0 n
      rw [c14_tau0 n hn]; simp [hf0]
    · intro j hj
      rw [c14_improving_iff n hn, ht, ht, min_eq_left (by omega), min_eq_left (by omega)]
      exact (hfs j hj).1
    · intro σ _
      by_contra hc
      push Not at hc
      have hi : (space n).IsImprovingMove (t len) σ := ⟨by assumption, hc⟩
      rw [c14_improving_iff n hn, ht, min_self] at hi
      exact hfmax _ hi
    · rfl
    · intro j l hl
      have hj : j < len := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.1 hl).1
      have := (hfs j hj).2 l hl
      unfold Realizes
      rw [ht, ht, min_eq_left (by omega), min_eq_left (by omega)]
      exact this
  · intro ℓ t ht0 htmax
    let f : ℕ → Var → ℕ := fun j => statesOf n (t j).1
    have hf0 : f 0 = zeroS := by
      funext v; simp only [f, ht0]; exact (states_determine_tour n hn).2.2 v
    have hstep : ∀ j < ℓ, AStep n (f j) (f (j + 1)) :=
      fun j hj => (c14_improving_iff n hn _ _).1 (htmax.1 j hj)
    have hmax : ∀ s', ¬ AStep n (f ℓ) s' := by
      intro s' hs'
      have hv := c14_astep_valid hs'
      have hi := (c14_improving_iff n hn (t ℓ) (c14_sol n hn s' hv)).2
        (by rw [c14_statesOf_sol]; exact hs')
      have := htmax.2 _ hi.1
      have := hi.2
      omega
    obtain ⟨L, hLlen, hLreal, hLre⟩ := abs_maximal n hn (fun s => edgeSetWeight (weight n) (tourOf n s))
      (fun s s' hs hv h => c14_measure n hn s s' hs hv h) ℓ f hf0 hstep hmax
    have hlenL := c14_length_of_rearr hLre
    refine ⟨⟨L, ⟨hLlen, fun j l hl => hLreal j l hl⟩, hLre⟩, ?_, ?_⟩
    · intro h1; rw [← hLlen, hlenL]; exact (length_P n hn).1 h1
    · intro h2; rw [← hLlen, hlenL]; exact (length_P n hn).2 h2

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∃ t : ℕ → (space n).Sol, (t 0).1 = tau0 n ∧ (space n).IsMaximalSeq (P n).length t ∧
      HasLabels n (P n).length t (P n)) ∧
    ∀ (ℓ : ℕ) (t : ℕ → (space n).Sol), (t 0).1 = tau0 n → (space n).IsMaximalSeq ℓ t →
      (∃ L : List Label, HasLabels n ℓ t L ∧ IsRearrangement (P n) L) ∧
        (n = 1 → ℓ = 3) ∧ (2 ≤ n → ℓ = 9 * 2 ^ (n - 1) - 7) := by
  apply TwoOptAllExp.TSP.corollary_14_proof <;> assumption
