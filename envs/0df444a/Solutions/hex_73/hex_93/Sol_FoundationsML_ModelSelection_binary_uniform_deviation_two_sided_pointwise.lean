-- Prove2me | solution 1 for FoundationsML.ModelSelection.binary_uniform_deviation_two_sided_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:46:31.834024+00:00
-- url     : https://prove2.me/submissions/03448016-fe5c-47dc-a604-c0dfa49fc4ec

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_e4.hex_48.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_pointwise
import Theorems.hex_1b.hex_31.Thm_FoundationsML_ModelSelection_rademacher_complexity_neg

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤
        RademacherComplexity D H m + Real.sqrt (Real.log (2 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H,
        |GeneralizationError D c h - EmpiricalError S c h| ≤
          RademacherComplexity D H m + Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set N : (X → ℝ) → (X → ℝ) := fun h x => -h x with hN
  have e2 : 1 / (δ / 2) = 2 / δ := by field_simp
  obtain ⟨M1, P1⟩ := binary_uniform_deviation_pointwise D c hc hc_meas H hHne hH hH_meas H0 hH0c
    hH0s hH0d m hm (δ / 2) (by positivity) (by linarith)
  rw [e2] at M1 P1
  obtain ⟨M2, P2⟩ := binary_uniform_deviation_pointwise D c hc hc_meas (N '' H) (hHne.image N)
    (by
      rintro _ ⟨h, hh, rfl⟩ x
      rcases hH h hh x with a | a
      · right; simp [hN, a]
      · left; simp [hN, a])
    (by rintro _ ⟨h, hh, rfl⟩; exact (hH_meas h hh).neg)
    (N '' H0) (hH0c.image N) (Set.image_mono hH0s)
    (by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨q, hq, hlim⟩ := hH0d h hh
      exact ⟨fun n => N (q n), fun n => ⟨q n, hq n, rfl⟩, fun x => (hlim x).neg⟩)
    m hm (δ / 2) (by positivity) (by linarith)
  rw [e2, (rademacher_complexity_neg D m H).2] at M2 P2
  have hR : ∀ h ∈ H, GeneralizationError D c (N h) = 1 - GeneralizationError D c h := by
    intro h hh
    unfold GeneralizationError
    have hs : MeasurableSet {x | h x ≠ c x} :=
      (measurableSet_eq_fun (hH_meas h hh) hc_meas).compl
    have : {x | N h x ≠ c x} = {x | h x ≠ c x}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, hN]
      rcases hH h hh x with a | a <;> rcases hc x with b | b <;> rw [a, b] <;> norm_num
    rw [this]
    exact probReal_compl_eq_one_sub hs
  have hE : ∀ h ∈ H, ∀ S : Fin m → X, EmpiricalError S c (N h) = 1 - EmpiricalError S c h := by
    intro h hh S
    unfold EmpiricalError
    have hf : (Finset.univ.filter (fun i : Fin m => N h (S i) ≠ c (S i))) =
        Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i))) := by
      apply Finset.filter_congr
      intro i _
      simp only [hN, not_not]
      rcases hH h hh (S i) with a | a <;> rcases hc (S i) with b | b <;> rw [a, b] <;> norm_num
    rw [hf]
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m => h (S i) ≠ c (S i))
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hc' : ((Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i)))).card : ℝ) =
        m - (Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hcard
      push_cast at this
      linarith
    rw [hc']
    field_simp
  set s := Real.sqrt (Real.log (2 / δ) / (2 * m))
  set G1 := {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m + s}
  set G2 := {S : Fin m → X | ∀ h ∈ N '' H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m + s}
  have hG : {S : Fin m → X | ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤
      RademacherComplexity D H m + s} = G1 ∩ G2 := by
    ext S
    simp only [G1, G2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.forall_mem_image]
    constructor
    · intro hS
      refine ⟨fun h hh => ?_, fun h hh => ?_⟩
      · have := (abs_le.mp (hS h hh)).2; linarith
      · rw [hR h hh, hE h hh S]
        have := (abs_le.mp (hS h hh)).1; linarith
    · rintro ⟨h1, h2⟩ h hh
      have a := h1 h hh
      have b := h2 hh
      rw [hR h hh, hE h hh S] at b
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hG]
  refine ⟨M1.inter M2, ?_⟩
  have hU := measureReal_union_add_inter (μ := μ) (s := G1) M2
  have h1 : μ.real (G1 ∪ G2) ≤ 1 := measureReal_le_one
  have q1 : 1 - δ / 2 ≤ μ.real G1 := P1
  have q2 : 1 - δ / 2 ≤ μ.real G2 := P2
  show 1 - δ ≤ μ.real (G1 ∩ G2)
  linarith
