-- Prove2me | solution 1 for KunenZF.kunen_inconsistency_zfc
-- status  : ACCEPTED   (disprove)
-- author  : @Secousses
-- created : 2026-11-27T07:21:07.814411+00:00
-- url     : https://prove2.me/submissions/91feaa01-6a5c-4793-b8f7-02050573b299

import Mathlib
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage

set_option autoImplicit false


open FirstOrder FirstOrder.Language

open KunenZF KunenZF.SFormulaJ

/-- The empty structure, with `j` the (vacuous) function and `∈` interpreted as `False`. -/
private instance emptyStr : setLangJ.Structure (PEmpty.{1}) where
  funMap := fun {n} f xs => by cases f; exact xs 0
  RelMap := fun _ _ => False

/-- Every universal closure `closeJ φ` holds in the empty structure: it quantifies over
`Fin (varBoundJ φ + 1) → M`, a type with no elements. -/
private lemma closeJ_realize_empty (φ : SFormulaJ) : (PEmpty.{1}) ⊨ closeJ φ := by
  unfold closeJ
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_iAlls]
  intro i
  exact (i 0).elim

/-- Same for the pure universal closure `close φ` transported along `incl`. -/
private lemma close_realize_empty (φ : ContinuumHypothesis.SFormula) :
    (PEmpty.{1}) ⊨ incl.onSentence (ContinuumHypothesis.SFormula.close φ) := by
  let _ : ContinuumHypothesis.setLang.Structure (PEmpty.{1}) := incl.reduct _
  rw [LHom.realize_onSentence]
  unfold ContinuumHypothesis.SFormula.close
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_iAlls]
  intro i
  exact (i 0).elim

private lemma empty_models_reinhardt : (PEmpty.{1}) ⊨ reinhardtTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  simp only [reinhardtTheory, ZFj, ElemSchema, Set.mem_union, Set.mem_image,
    Set.mem_singleton_iff] at hσ
  rcases hσ with ((((⟨τ, hτ, rfl⟩ | ⟨τ, _, rfl⟩) | ⟨τ, _, rfl⟩) | ⟨τ, _, rfl⟩) | rfl)
  · obtain ⟨φ, _, rfl⟩ := hτ
    exact close_realize_empty φ
  · exact closeJ_realize_empty _
  · exact closeJ_realize_empty _
  · exact closeJ_realize_empty _
  · exact closeJ_realize_empty _


private lemma empty_models_zfc : (PEmpty.{1}) ⊨ zfcReinhardtTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  simp only [zfcReinhardtTheory, Set.mem_union, Set.mem_singleton_iff] at hσ
  rcases hσ with hσ | rfl
  · exact empty_models_reinhardt.realize_of_mem σ hσ
  · exact close_realize_empty _

theorem solution : ¬ (∀ {M : Type} [setLangJ.Structure M], ¬ (M ⊨ zfcReinhardtTheory)) := by
  intro h
  exact h (M := PEmpty.{1}) empty_models_zfc

#print axioms solution
