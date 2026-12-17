-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.lemma_4_2_privacy_transfer
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T03:46:46.311926+00:00
-- url     : https://prove2.me/submissions/784b0c91-bcbd-4b91-a95f-0593964ab808

import Mathlib
import Definitions.hex_d1.hex_6c.Def_ITPIRPreproc_MatchVec_CompilerRoundModels

open MeasureTheory
open scoped ENNReal

open ITPIRPreproc.MatchVec

namespace PIRPrivacyAux

open ITPIRPreproc.MatchVec.WordRAM

theorem tapeLaw_isProb : IsProbabilityMeasure tapeLaw := by
  unfold tapeLaw; infer_instance

theorem measurable_tape0 : Measurable fun ω : Tapes => tape ω 0 :=
  measurable_pi_lambda _ fun k => measurable_pi_apply (0, k)

/-- The adversary coin tape (tape `0`) of the experiment is a fair-coin tape. -/
theorem coin_law (B : Set (ℕ → Bool)) (hB : MeasurableSet B) :
    tapeLaw {ω | tape ω 0 ∈ B} = coinTape B := by
  have hmap : tapeLaw.map (fun ω : Tapes => tape ω 0) = coinTape := by
    have hc : (fun ω : Tapes => tape ω 0) =
        (fun f : ℕ → ℕ → Bool => f 0) ∘ (MeasurableEquiv.curry ℕ ℕ Bool) := by
      funext ω; rfl
    rw [hc, ← Measure.map_map (measurable_pi_apply 0) (MeasurableEquiv.measurable _)]
    have h1 := Measure.infinitePi_map_curry
      (fun (_ : ℕ) (_ : ℕ) => (PMF.uniformOfFintype Bool).toMeasure)
    have h2 : tapeLaw.map (MeasurableEquiv.curry ℕ ℕ Bool) =
        Measure.infinitePi fun _ : ℕ =>
          Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure := h1
    rw [h2, Measure.infinitePi_map_eval]
    rfl
  rw [← hmap, Measure.map_apply measurable_tape0 hB]
  rfl

theorem history_zero (S : Scheme) (n lam : ℕ) (D : Fin n → Bool) (A : Adversary n)
    (ω : Tapes) : history S n lam D A ω 0 = [] := rfl

end PIRPrivacyAux

open ITPIRPreproc.MatchVec.WordRAM PIRPrivacyAux in
theorem solution (S : Scheme) (n lam : ℕ)
    (h : IndexUniformStep S n lam) : StepPrivate S n lam := by
  intro D
  obtain ⟨step, hm1, hm2, hfac⟩ := h D
  refine ⟨step, ?_⟩
  have := tapeLaw_isProb
  -- Step 1: sum the per-index factorization over the (finitely many) current targets.
  have hsum : ∀ (A : Adversary n), A.IsMeasurable → ∀ (j : ℕ) (B : Set (ℕ → Bool)),
      MeasurableSet B → ∀ (qs : List (List Bool)) (q : List Bool),
      tapeLaw {ω | tape ω 0 ∈ B ∧ (history S n lam D A ω j).map Round.query = qs ∧
          (roundAt S n lam D A ω j).query = q} =
        tapeLaw {ω | tape ω 0 ∈ B ∧ (history S n lam D A ω j).map Round.query = qs} *
          step j qs q := by
    intro A hA j B hB qs q
    have e1 : {ω | tape ω 0 ∈ B ∧ (history S n lam D A ω j).map Round.query = qs ∧
          (roundAt S n lam D A ω j).query = q} =
        ⋃ i, (indexedPrefix S n lam D A j B qs i ∩
          {ω | (roundAt S n lam D A ω j).query = q}) := by
      ext ω
      simp only [indexedPrefix, queryPrefix, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨_, ⟨h1, rfl, h2⟩, h3⟩
      · rintro ⟨i, ⟨h1, -, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
    have e2 : {ω | tape ω 0 ∈ B ∧ (history S n lam D A ω j).map Round.query = qs} =
        ⋃ i, indexedPrefix S n lam D A j B qs i := by
      ext ω
      simp only [indexedPrefix, queryPrefix, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨_, h1, rfl, h2⟩
      · rintro ⟨i, h1, -, h2⟩
        exact ⟨h1, h2⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun i => indexedPrefix S n lam D A j B qs i) := by
      intro i i' hne
      refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
      exact h1.2.1.symm.trans h2.2.1
    rw [e1, e2, measure_iUnion (fun i i' hne => (hdisj hne).mono Set.inter_subset_left
        Set.inter_subset_left) (fun i => hm2 A hA j B hB qs q i),
      measure_iUnion hdisj (fun i => hm1 A hA j B hB qs i), ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => hfac A hA j B hB qs q i
  -- Step 2: by induction on `j`, the coins are independent of the query prefix.
  have hind : ∀ (A : Adversary n), A.IsMeasurable → ∀ (B : Set (ℕ → Bool)), MeasurableSet B →
      ∀ (j : ℕ) (qs : List (List Bool)),
      tapeLaw {ω | tape ω 0 ∈ B ∧ (history S n lam D A ω j).map Round.query = qs} =
        coinTape B * tapeLaw {ω | (history S n lam D A ω j).map Round.query = qs} := by
    intro A hA B hB j
    induction j with
    | zero =>
      intro qs
      simp only [history_zero, List.map_nil]
      by_cases hq : ([] : List (List Bool)) = qs
      · simp only [hq, and_true, Set.ofPred_true, measure_univ, mul_one]
        exact coin_law B hB
      · simp [hq]
    | succ j ih =>
      intro qs
      rcases List.eq_nil_or_concat qs with rfl | ⟨qs0, q, rfl⟩
      · simp
      · have key : ∀ ω, (history S n lam D A ω (j + 1)).map Round.query = qs0 ++ [q] ↔
            (history S n lam D A ω j).map Round.query = qs0 ∧
              (roundAt S n lam D A ω j).query = q := by
          intro ω
          rw [history_succ_roundAt, List.map_append, List.map_singleton]
          constructor
          · intro he
            obtain ⟨h1, h2⟩ := List.append_inj' he rfl
            exact ⟨h1, List.singleton_inj.mp h2⟩
          · rintro ⟨h1, h2⟩
            rw [h1, h2]
        simp only [List.concat_eq_append, key]
        rw [hsum A hA j B hB qs0 q, ih qs0]
        have hu := hsum A hA j Set.univ MeasurableSet.univ qs0 q
        simp only [Set.mem_univ, true_and] at hu
        rw [hu, mul_assoc]
  intro A hA j B hB qs q
  rw [hsum A hA j B hB qs q, hind A hA B hB j qs]
