-- Prove2me | solution 1 for GlobalTheory.Mean4O.CalcModel.diag_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:32.037661+00:00
-- url     : https://prove2.me/submissions/a3e02cf8-c7e2-4a33-b468-3b3447ea0937

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Theorems.hex_f3.hex_88.Thm_GlobalTheory_Mean4O_CalcModel_continuous_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel
theorem solution {J : Type} [Fintype J] {e : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (e + 1) => J → ℝ) ℝ)
    (hs : ∀ (v : Fin (e + 1) → J → ℝ) (ρ : Equiv.Perm (Fin (e + 1))), F (v ∘ ρ) = F v) (d : J → ℝ)
    (h : ∀ a, F (Fin.cons d fun _ => a) = 0) (a : J → ℝ) (t : ℝ) : F (fun _ => a + t • d) = F (fun _ => a) := by
  let Fc : ContinuousMultilinearMap ℝ (fun _ : Fin (e + 1) => J → ℝ) ℝ := ⟨F, continuous_form F⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (fun _ => a + t • d)) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => fun _ : Fin (e + 1) => a + t • d) (fun _ => d) t :=
      hasDerivAt_pi.2 fun _ => by simpa using ((hasDerivAt_id t).smul_const d).const_add a
    have h2 := (Fc.hasFDerivAt (fun _ => a + t • d)).comp_hasDerivAt t h1
    rw [ContinuousMultilinearMap.linearDeriv_apply] at h2
    refine h2.congr_deriv (Finset.sum_eq_zero fun i _ => ?_)
    refine Eq.trans (congrArg F ?_) ((hs _ (Equiv.swap 0 i)).trans (h (a + t • d)))
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · rw [Function.update_of_ne hl, Function.comp_apply]
      have : Equiv.swap 0 i l ≠ 0 := fun h0 => hl (by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h0
        exact h0)
      obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.2 this
      rw [← hl', Fin.cons_succ]
  simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
