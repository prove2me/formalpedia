-- Prove2me | solution 1 for analyticOnNhd_eq_of_eqOn_posReal_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:00:48.043034+00:00
-- url     : https://prove2.me/submissions/2e9121e4-88ba-4913-bd32-d6c5bf5c9c43

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Theorems.hex_06.hex_47.Thm_analyticOnNhd_eq_of_eqOn_posReal

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Topology
public section
noncomputable section
theorem _root_.solution {ι : Type*} [Fintype ι]
    {F G : (ι → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hG : AnalyticOnNhd ℂ G univ)
    (hEq : ∀ b : ι → ℝ, (∀ i, 0 < b i) →
      F (fun i ↦ (b i : ℂ)) = G (fun i ↦ (b i : ℂ))) : F = G := by
  classical
  have hstep : ∀ s : Finset ι, ∀ b : ι → ℂ,
      (∀ i, i ∉ s → ∃ x : ℝ, 0 < x ∧ b i = (x : ℂ)) → F b = G b := by
    intro s
    induction s using Finset.induction with
    | empty =>
        intro b hb
        choose r hr hbr using fun i ↦ hb i (by simp)
        have hb_eq : b = fun i ↦ (r i : ℂ) := by
          funext i
          exact hbr i
        rw [hb_eq]
        exact hEq r hr
    | @insert a s ha ih =>
        intro b hb
        let L : ℂ → (ι → ℂ) := fun w ↦ Function.update b a w
        have hL : AnalyticOnNhd ℂ L univ := by
          intro w _
          apply AnalyticAt.pi
          intro i
          by_cases hia : i = a
          · subst i
            have heq : (fun x : ℂ ↦ L x a) = id := by
              funext x
              simp [L]
            rw [heq]
            exact analyticAt_id
          · simpa [L, hia] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ b i) w)
        have hslices : (fun w ↦ F (L w)) = (fun w ↦ G (L w)) := by
          apply analyticOnNhd_eq_of_eqOn_posReal
          · intro w _
            exact (hF (L w) (mem_univ _)).comp_of_eq (hL w (mem_univ _)) rfl
          · intro w _
            exact (hG (L w) (mem_univ _)).comp_of_eq (hL w (mem_univ _)) rfl
          · intro x hx
            apply ih
            intro i his
            by_cases hia : i = a
            · subst i
              exact ⟨x, hx, by simp [L]⟩
            · simpa [L, hia] using hb i (by simp [his, hia])
        have := congrFun hslices (b a)
        simpa [L] using this
  funext b
  exact hstep Finset.univ b (by simp)
