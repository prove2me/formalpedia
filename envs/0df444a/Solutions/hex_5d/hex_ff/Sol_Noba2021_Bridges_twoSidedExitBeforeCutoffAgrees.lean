-- Prove2me | solution 1 for Noba2021.Bridges.twoSidedExitBeforeCutoffAgrees
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:42:46.555643+00:00
-- url     : https://prove2.me/submissions/6720af59-38c5-434d-8e56-a69fe17ec548

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_11.hex_61.Thm_Noba2021_Bridges_passageAgreesBeforeCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (a q : ℝ) (s : WithTop ℝ≥0)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<s → Y t=Z t) :
    let U (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => p t) a ()
    let D (p : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => p t) 0 ()
    (min (U Y) (D Y)<s ↔ min (U Z) (D Z)<s) ∧
    (min (U Y) (D Y)<s →
      (if U Y<D Y then disc q (U Y) else 0)=(if U Z<D Z then disc q (U Z) else 0) ∧
      (if D Y<U Y then disc q (D Y) else 0)=(if D Z<U Z then disc q (D Z) else 0)) := by
  dsimp only
  let U (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => p t) a ()
  let D (p : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => p t) 0 ()
  have hNeg (p : ℝ≥0 → ℝ) :
      firstAbove (fun t (_ : Unit) => -p t) 0 ()=D p := by
    unfold D firstAbove firstBelow
    simp only [neg_pos]
  have hU (p r : ℝ≥0 → ℝ) (he : ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<s → p t=r t)
      (ht : U p<s) : U r=U p :=
    Noba2021.Bridges.passageAgreesBeforeCutoff p r a s he (Or.inl ht)
  have hD (p r : ℝ≥0 → ℝ) (he : ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<s → p t=r t)
      (ht : D p<s) : D r=D p := by
    rw [← hNeg p] at ht
    rw [← hNeg p,← hNeg r]
    exact Noba2021.Bridges.passageAgreesBeforeCutoff (fun t => -p t) (fun t => -r t) 0 s
      (fun t h => congrArg Neg.neg (he t h)) (Or.inl ht)
  have h' (t : ℝ≥0) (ht : (t:WithTop ℝ≥0)<s) : Z t=Y t := (h t ht).symm
  have H (y z : WithTop ℝ≥0) (h1 : y<s → z=y) (h2 : z<s → y=z) : y<s ↔ z<s :=
    ⟨fun hy => (h1 hy).symm ▸ hy,fun hz => (h2 hz).symm ▸ hz⟩
  have Hu := H (U Y) (U Z) (hU Y Z h) (hU Z Y h')
  have Hd := H (D Y) (D Z) (hD Y Z h) (hD Z Y h')
  change (min (U Y) (D Y)<s ↔ min (U Z) (D Z)<s) ∧ _
  refine ⟨by rw [min_lt_iff,min_lt_iff,Hu,Hd],?_⟩
  intro hh
  change (if U Y<D Y then disc q (U Y) else 0)=(if U Z<D Z then disc q (U Z) else 0) ∧
      (if D Y<U Y then disc q (D Y) else 0)=(if D Z<U Z then disc q (D Z) else 0)
  rcases min_lt_iff.mp hh with hu|hd
  · have he := hU Y Z h hu
    by_cases h0 : D Y<s
    · have hD' := hD Y Z h h0
      rw [he,hD']
      exact ⟨rfl,rfl⟩
    · have h1 : s≤D Y := le_of_not_gt h0
      have h2 : s≤D Z := le_of_not_gt (fun hz => h0 (Hd.mpr hz))
      have hY : U Y<D Y := hu.trans_le h1
      have hZ : U Z<D Z := he.symm ▸ (hu.trans_le h2)
      rw [if_pos hY,if_pos hZ,if_neg hY.not_gt,if_neg hZ.not_gt,he]
      exact ⟨rfl,rfl⟩
  · have he := hD Y Z h hd
    by_cases h0 : U Y<s
    · have hU' := hU Y Z h h0
      rw [he,hU']
      exact ⟨rfl,rfl⟩
    · have h1 : s≤U Y := le_of_not_gt h0
      have h2 : s≤U Z := le_of_not_gt (fun hz => h0 (Hu.mpr hz))
      have hY : D Y<U Y := hd.trans_le h1
      have hZ : D Z<U Z := he.symm ▸ (hd.trans_le h2)
      rw [if_neg hY.not_gt,if_neg hZ.not_gt,if_pos hY,if_pos hZ,he]
      exact ⟨rfl,rfl⟩
