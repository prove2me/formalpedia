-- Prove2me | solution 1 for GlobalTheory.FGDepth.CharBound.isInt_prod_rename
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:43:09.588921+00:00
-- url     : https://prove2.me/submissions/3e20af47-c9c0-4fc0-9ddb-cea0d5ee05e5

import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.PGsh
variable {C : Type} [Field C]

theorem solution (v : AddValuation C (WithTop ℝ)) (i d : ℕ)
    (χ : Fin i → MvPowerSeries (Fin d) C) (h : ∀ b, MvIsInt v (χ b)) :
    MvIsInt v (∏ b, subst (fun e : Fin d =>
      (X (⟨b, e⟩ : Σ _ : Fin i, Fin d) : MvPowerSeries (Σ _ : Fin i, Fin d) C)) (χ b)) := by
  classical
  have hone : MvIsInt v (1 : MvPowerSeries (Σ _ : Fin i, Fin d) C) := by
    intro α
    unfold IsIntV
    rw [coeff_one]
    split_ifs <;> simp
  have hmul {f g : MvPowerSeries (Σ _ : Fin i, Fin d) C}
      (hf : MvIsInt v f) (hg : MvIsInt v g) : MvIsInt v (f * g) := by
    intro α
    unfold IsIntV
    rw [coeff_mul]
    apply v.map_le_sum
    intro t ht
    rw [v.map_mul]
    exact add_nonneg (hf t.1) (hg t.2)
  have hren (b : Fin i) : MvIsInt v (subst (fun e : Fin d =>
      (X (⟨b, e⟩ : Σ _ : Fin i, Fin d) : MvPowerSeries (Σ _ : Fin i, Fin d) C)) (χ b)) := by
    have hr : subst (fun e : Fin d =>
        (X (⟨b, e⟩ : Σ _ : Fin i, Fin d) : MvPowerSeries (Σ _ : Fin i, Fin d) C)) (χ b) =
        rename (fun e : Fin d => (⟨b, e⟩ : Σ _ : Fin i, Fin d)) (χ b) := by
      simpa only [Function.comp_def] using
        (rename_eq_subst (fun e : Fin d => (⟨b, e⟩ : Σ _ : Fin i, Fin d)) (χ b)).symm
    rw [hr]
    intro α
    unfold IsIntV
    rw [coeff_rename]
    apply v.map_le_sum
    intro t ht
    exact h b t
  have hprod (s : Finset (Fin i)) : MvIsInt v (∏ b ∈ s, subst (fun e : Fin d =>
      (X (⟨b, e⟩ : Σ _ : Fin i, Fin d) : MvPowerSeries (Σ _ : Fin i, Fin d) C)) (χ b)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | @insert b s hb hs =>
      rw [Finset.prod_insert hb]
      exact hmul (hren b) hs
  exact hprod Finset.univ

#check solution
#print axioms solution
