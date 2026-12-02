-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.wn_cmono
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:26:03.918655+00:00
-- url     : https://prove2.me/submissions/6e9f87fa-687e-4f2e-b431-31d0a216750c

import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Mathlib.Tactic
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (ζ0 c : ℂ) (j l a b : ℕ) :
    wn a b (fun x => c * mono ζ0 j l x) ζ0 = c * wn a b (mono ζ0 j l) ζ0  := by
  have key : ∀ (D : (ℂ → ℂ) → (ℂ → ℂ)), (∀ g, D (fun x => c * g x) = fun x => c * D g x) →
      ∀ n g, D^[n] (fun x => c * g x) = fun x => c * D^[n] g x := by
    intro D hD n
    induction n with
    | zero => intro g; rfl
    | succ n ih => intro g; rw [Function.iterate_succ_apply, hD, ih]; rfl
  have hlin : ∀ (f : ℂ → ℂ) (ζ : ℂ), fderiv ℝ (fun x => c * f x) ζ = c • fderiv ℝ f ζ := by
    intro f ζ
    by_cases hc : c = 0
    · subst hc; simp
    by_cases hd : DifferentiableAt ℝ f ζ
    · exact fderiv_const_mul hd c
    · have hn : ¬ DifferentiableAt ℝ (fun x => c * f x) ζ := fun h => hd (by simpa [hc] using h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hd]; simp
  have h1 : ∀ g, NF.dZ (fun x => c * g x) = fun x => c * NF.dZ g x := by
    intro g; funext ζ; unfold NF.dZ; rw [hlin]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have h2 : ∀ g, NF.dZb (fun x => c * g x) = fun x => c * NF.dZb g x := by
    intro g; funext ζ; unfold NF.dZb; rw [hlin]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  unfold wn
  rw [key _ h2 b (mono ζ0 j l), key _ h1 a (dZb^[b] (mono ζ0 j l))]

