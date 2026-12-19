-- Prove2me | solution 1 for OAI.HadwigerCounterexample.corollary_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:58:52.387823+00:00
-- url     : https://prove2.me/submissions/69663151-65e9-4aff-86bd-098375ae9234

import Mathlib
import Definitions.hex_96.hex_f3.Def_HadwigerMatching_Defs
import Definitions.hex_7d.hex_12.Def_ListHadwiger
import Definitions.hex_53.hex_f1.Def_HadwigerCounterexample_Fractional
import Theorems.hex_4b.hex_e2.Thm_OAI_HadwigerCounterexample_exists_counterexamples

namespace FracChrom

open Finset
open OAI.HadwigerMatching OAI.LinearListHadwiger OAI.HadwigerCounterexample

variable {V : Type} [Fintype V] [DecidableEq V]

def fracSet (G : SimpleGraph V) : Set ℝ :=
  {c : ℝ | ∃ μ : Finset V → ℝ,
    ((∀ I, 0 ≤ μ I) ∧ (∀ I, ¬(∀ v ∈ I, ∀ u ∈ I, ¬G.Adj v u) → μ I = 0) ∧
      ∀ v, 1 ≤ ∑ I, if v ∈ I then μ I else 0) ∧ ∑ I, μ I = c}

lemma fracSet_nonneg {G : SimpleGraph V} {c : ℝ} (hc : c ∈ fracSet G) : 0 ≤ c := by
  obtain ⟨μ, ⟨hpos, -, -⟩, rfl⟩ := hc
  exact Finset.sum_nonneg fun I _ => hpos I

lemma fracSet_bddBelow (G : SimpleGraph V) : BddBelow (fracSet G) :=
  ⟨0, fun _ hc => fracSet_nonneg hc⟩

/-- Weight one on every singleton is a fractional colouring, so the feasible set is nonempty. -/
lemma fracSet_nonempty (G : SimpleGraph V) : (fracSet G).Nonempty := by
  classical
  refine ⟨_, (fun I : Finset V => if I.card = 1 then (1 : ℝ) else 0), ⟨?_, ?_, ?_⟩, rfl⟩
  · intro I; positivity
  · intro I hI
    by_contra hne
    have hcard : I.card = 1 := by
      by_contra h; simp [h] at hne
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    refine hI ?_
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    exact G.irrefl
  · intro v
    have key : (∑ I : Finset V, if v ∈ I then (if I.card = 1 then (1 : ℝ) else 0) else 0)
        = (if v ∈ ({v} : Finset V) then
            (if ({v} : Finset V).card = 1 then (1 : ℝ) else 0) else 0) := by
      refine Finset.sum_eq_single_of_mem ({v} : Finset V) (Finset.mem_univ _) ?_
      intro I _ hIne
      by_cases hv : v ∈ I
      · by_cases hc : I.card = 1
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
          rw [Finset.mem_singleton] at hv
          exact absurd (by rw [hv]) hIne
        · simp [hv, hc]
      · simp [hv]
    rw [key]
    simp

/-- Double counting vertex-set incidences: `|V| ≤ α(G) · c` for every feasible total weight. -/
lemma card_le_indepNum_mul {G : SimpleGraph V} {c : ℝ} (hc : c ∈ fracSet G) :
    (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) * c := by
  classical
  obtain ⟨μ, ⟨hpos, hsupp, hcov⟩, rfl⟩ := hc
  have step1 : (Fintype.card V : ℝ) ≤ ∑ v : V, ∑ I : Finset V, (if v ∈ I then μ I else 0) := by
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => hcov v
  have step2 : (∑ v : V, ∑ I : Finset V, (if v ∈ I then μ I else 0))
      = ∑ I : Finset V, (I.card : ℝ) * μ I := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have step3 : (∑ I : Finset V, (I.card : ℝ) * μ I)
      ≤ ∑ I : Finset V, (G.indepNum : ℝ) * μ I := by
    refine Finset.sum_le_sum fun I _ => ?_
    rcases eq_or_lt_of_le (hpos I) with h | h
    · rw [← h]; simp
    · have hind : ∀ v ∈ I, ∀ u ∈ I, ¬ G.Adj v u := by
        by_contra hcon
        exact absurd (hsupp I hcon) (ne_of_gt h)
      have hcard : (I.card : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast SimpleGraph.IsIndepSet.card_le_indepNum (G := G) (t := I)
          (fun a ha b hb _ => hind a ha b hb)
      exact mul_le_mul_of_nonneg_right hcard h.le
  calc (Fintype.card V : ℝ) ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ = (G.indepNum : ℝ) * ∑ I : Finset V, μ I := by rw [← Finset.mul_sum]

/-- The colour class of `j` under a colouring `C`. -/
def colorClass {G : SimpleGraph V} {k : ℕ} (C : G.Coloring (Fin k)) (j : Fin k) : Finset V :=
  Finset.univ.filter (fun v => C v = j)

open Classical in
/-- The fractional colouring induced by a proper colouring: weight one on each nonempty class. -/
noncomputable def colorWeight {G : SimpleGraph V} {k : ℕ} (C : G.Coloring (Fin k))
    (I : Finset V) : ℝ :=
  if (∃ j : Fin k, I = colorClass C j) ∧ I.Nonempty then 1 else 0

/-- A proper `k`-colouring gives a fractional colouring of total weight at most `k`. -/
lemma frac_le_of_colorable {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k) :
    sInf (fracSet G) ≤ (k : ℝ) := by
  classical
  obtain ⟨C⟩ := h
  have hmem : (∑ I : Finset V, colorWeight C I) ∈ fracSet G := by
    refine ⟨colorWeight C, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro I
      unfold colorWeight
      split <;> norm_num
    · intro I hI
      unfold colorWeight
      rw [if_neg]
      rintro ⟨⟨j, rfl⟩, -⟩
      refine hI ?_
      intro a ha b hb hab
      have ha' : C a = j := by simpa [colorClass] using ha
      have hb' : C b = j := by simpa [colorClass] using hb
      exact C.valid hab (ha'.trans hb'.symm)
    · intro v
      have hvmem : v ∈ colorClass C (C v) := by simp [colorClass]
      have hone : colorWeight C (colorClass C (C v)) = 1 := by
        unfold colorWeight
        rw [if_pos]
        exact ⟨⟨C v, rfl⟩, ⟨v, hvmem⟩⟩
      calc (1 : ℝ)
          = (if v ∈ colorClass C (C v) then colorWeight C (colorClass C (C v)) else 0) := by
            rw [if_pos hvmem, hone]
        _ ≤ ∑ I : Finset V, (if v ∈ I then colorWeight C I else 0) := by
            refine Finset.single_le_sum (f := fun I => if v ∈ I then colorWeight C I else 0)
              ?_ (Finset.mem_univ _)
            intro I _
            split
            · unfold colorWeight; split <;> norm_num
            · exact le_refl 0
  have hle : (∑ I : Finset V, colorWeight C I) ≤ (k : ℝ) := by
    have hsum : (∑ I : Finset V, colorWeight C I)
        = ((Finset.univ.filter
            (fun I : Finset V => (∃ j : Fin k, I = colorClass C j) ∧ I.Nonempty)).card : ℝ) := by
      rw [← Finset.sum_boole]
      rfl
    rw [hsum]
    have hsub : Finset.univ.filter
        (fun I : Finset V => (∃ j : Fin k, I = colorClass C j) ∧ I.Nonempty)
        ⊆ Finset.univ.image (colorClass C) := by
      intro I hI
      rw [Finset.mem_filter] at hI
      obtain ⟨j, rfl⟩ := hI.2.1
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcard : (Finset.univ.filter
        (fun I : Finset V => (∃ j : Fin k, I = colorClass C j) ∧ I.Nonempty)).card ≤ k := by
      calc _ ≤ (Finset.univ.image (colorClass C)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    exact_mod_cast hcard
  exact (csInf_le (fracSet_bddBelow G) hmem).trans hle


theorem corollary_1_2' (M : ℕ) : ∃ m : ℕ, max M 5 ≤ m ∧
    ∃ G : SimpleGraph (Fin m),
      (hadwigerNumber G : ℝ) < 26 * (m : ℝ) / 75 + 2 / 3 ∧
      26 * (m : ℝ) / 75 + 2 / 3 < (m : ℝ) / 2 ∧
      (m : ℝ) / 2 ≤ fractionalChromaticNumber G ∧
      fractionalChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) := by
  classical
  obtain ⟨m, hm, G, hα, -, hh, hchain, hchi, -, -, hfin⟩ :=
    OAI.HadwigerCounterexample.exists_counterexamples M
  refine ⟨m, hm, G, ?_, ?_, ?_, ?_⟩
  · have h' := (Rat.cast_lt (K := ℝ)).mpr hh
    push_cast at h'
    linarith
  · have h' := (Rat.cast_lt (K := ℝ)).mpr hchain
    push_cast at h'
    linarith
  · -- `m/2 ≤ χ_f`, from `α(G) ≤ 2` and the incidence count
    have hset : fractionalChromaticNumber G = sInf (FracChrom.fracSet G) := rfl
    rw [hset]
    refine le_csInf (FracChrom.fracSet_nonempty G) ?_
    intro c hc
    have hcnn : (0 : ℝ) ≤ c := FracChrom.fracSet_nonneg hc
    have hkey : (Fintype.card (Fin m) : ℝ) ≤ (G.indepNum : ℝ) * c :=
      FracChrom.card_le_indepNum_mul hc
    have hα' : (G.indepNum : ℝ) ≤ 2 := by exact_mod_cast hα
    have : (m : ℝ) ≤ 2 * c := by
      calc (m : ℝ) = (Fintype.card (Fin m) : ℝ) := by simp
        _ ≤ (G.indepNum : ℝ) * c := hkey
        _ ≤ 2 * c := mul_le_mul_of_nonneg_right hα' hcnn
    linarith
  · -- `χ_f ≤ χ`
    have hcol : G.Colorable G.chromaticNumber.toNat :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hfin)
    have hset : fractionalChromaticNumber G = sInf (FracChrom.fracSet G) := rfl
    rw [hset]
    exact FracChrom.frac_le_of_colorable hcol

end FracChrom

theorem solution (M : ℕ) : ∃ m : ℕ, max M 5 ≤ m ∧
    ∃ G : SimpleGraph (Fin m),
      (OAI.LinearListHadwiger.hadwigerNumber G : ℝ) < 26 * (m : ℝ) / 75 + 2 / 3 ∧
      26 * (m : ℝ) / 75 + 2 / 3 < (m : ℝ) / 2 ∧
      (m : ℝ) / 2 ≤ OAI.HadwigerCounterexample.fractionalChromaticNumber G ∧
      OAI.HadwigerCounterexample.fractionalChromaticNumber G
        ≤ (G.chromaticNumber.toNat : ℝ) :=
  FracChrom.corollary_1_2' M
