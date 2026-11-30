-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.gapLap_rev
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:13:22.04916+00:00
-- url     : https://prove2.me/submissions/23406f57-b84c-4ae6-9dc5-aa75464875ff

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RealSmulCj
import Definitions.hex_53.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_WeightVectorTensorEqDual
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset Matrix ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal

section
variable {n : ℕ}
theorem aux_card (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ b, P b ↔ Q (Fin.rev b)) :
    (univ.filter P).card = (univ.filter Q).card := by
  refine Finset.card_bij (fun a _ => Fin.rev a) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact (h a).mp ha
  · intro a _ b _ e
    exact Fin.rev_injective e
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    refine ⟨Fin.rev b, ?_, Fin.rev_rev b⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [h, Fin.rev_rev]; exact hb

theorem aux_p (ε : Fin n → Bool) : pOf (ε ∘ Fin.rev) = pOf ε := by
  unfold pOf
  exact aux_card _ _ (fun _ => Iff.rfl)

theorem aux_q (ε : Fin n → Bool) : qOf (ε ∘ Fin.rev) = qOf ε := by
  unfold qOf
  exact aux_card _ _ (fun _ => Iff.rfl)

theorem aux_h (ε : Fin n → Bool) : hNeed (ε ∘ Fin.rev) = hNeed ε := by
  unfold hNeed
  rw [aux_p, aux_q]

theorem aux_lt (a b : Fin n) : (a < b ↔ Fin.rev b < Fin.rev a) := Fin.rev_lt_rev.symm

theorem aux_rhoC (ε : Fin n → Bool) (a : Fin n) : rhoC (ε ∘ Fin.rev) a = -rhoC ε (Fin.rev a) := by
  have h1 : (univ.filter fun b => a < b ∧ (ε ∘ Fin.rev) b = (ε ∘ Fin.rev) a).card
      = (univ.filter fun b => b < Fin.rev a ∧ ε b = ε (Fin.rev a)).card :=
    aux_card _ _ (fun b => by
      simp only [Function.comp]
      rw [aux_lt a b])
  have h2 : (univ.filter fun b => b < a ∧ (ε ∘ Fin.rev) b = (ε ∘ Fin.rev) a).card
      = (univ.filter fun b => Fin.rev a < b ∧ ε b = ε (Fin.rev a)).card :=
    aux_card _ _ (fun b => by
      simp only [Function.comp]
      rw [aux_lt b a])
  unfold rhoC
  rw [h1, h2]; ring

theorem aux_rhoN (ε : Fin n → Bool) (a : Fin n) : rhoN (ε ∘ Fin.rev) a = -rhoN ε (Fin.rev a) := by
  have h1 : (univ.filter fun b => a < b ∧ (ε ∘ Fin.rev) b ≠ (ε ∘ Fin.rev) a).card
      = (univ.filter fun b => b < Fin.rev a ∧ ε b ≠ ε (Fin.rev a)).card :=
    aux_card _ _ (fun b => by
      simp only [Function.comp]
      rw [aux_lt a b])
  have h2 : (univ.filter fun b => b < a ∧ (ε ∘ Fin.rev) b ≠ (ε ∘ Fin.rev) a).card
      = (univ.filter fun b => Fin.rev a < b ∧ ε b ≠ ε (Fin.rev a)).card :=
    aux_card _ _ (fun b => by
      simp only [Function.comp]
      rw [aux_lt b a])
  unfold rhoN
  rw [h1, h2]; ring
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} (hg : GapLap ε lam h) :
    GapLap (ε ∘ Fin.rev) (lamd lam) h  := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, ?_, by rw [aux_h]; exact h3⟩
  · intro a b hab
    show -lam (Fin.rev b) < -lam (Fin.rev a)
    exact neg_lt_neg (h1 (Fin.rev_lt_rev.mpr hab))
  · intro a b hab
    have := h2 (Fin.rev a) (Fin.rev b) hab
    have e : lamd lam a - lamd lam b = -(lam (Fin.rev a) - lam (Fin.rev b)) := by
      unfold lamd; ring
    rw [e, abs_neg]; exact this

