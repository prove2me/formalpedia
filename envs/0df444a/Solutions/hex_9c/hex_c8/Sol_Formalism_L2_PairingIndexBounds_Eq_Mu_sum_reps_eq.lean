-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.sum_reps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:18.332738+00:00
-- url     : https://prove2.me/submissions/d33290e5-e592-4fe0-b3c1-78bffac995fc

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution {M Λ : AddSubgroup V} {S S' : Finset V} (hS : IsReps M Λ S) (hS' : IsReps M Λ S')
    (f : V → ℂ) (hf : ∀ x ∈ Λ, ∀ u ∈ Λ, u ∈ M → f (x + u) = f x) :
    ∑ x ∈ S, f x = ∑ x ∈ S', f x := by
  obtain ⟨h1, h2, h3⟩ := hS
  obtain ⟨h1', h2', h3'⟩ := hS'
  have hg : ∀ x ∈ S, ∃ x' ∈ S', x - x' ∈ M := fun x hx => h3' x (h1 x hx)
  choose! g hgS hgM using hg
  refine Finset.sum_bij (fun x _ => g x) (fun x hx => hgS x hx) ?_ ?_ ?_
  · intro a ha b hb hab
    refine h2 a ha b hb ?_
    have e : a - b = (a - g a) - (b - g b) := by rw [hab]; abel
    rw [e]; exact M.sub_mem (hgM a ha) (hgM b hb)
  · intro b hb
    obtain ⟨a, ha, hba⟩ := h3 b (h1' b hb)
    refine ⟨a, ha, h2' _ (hgS a ha) b hb ?_⟩
    have e : g a - b = -(a - g a) - (b - a) := by abel
    rw [e]; exact M.sub_mem (M.neg_mem (hgM a ha)) hba
  · intro a ha
    have hu : g a - a ∈ M := by
      have := M.neg_mem (hgM a ha); rwa [neg_sub] at this
    have := hf a (h1 a ha) (g a - a) (Λ.sub_mem (h1' _ (hgS a ha)) (h1 a ha)) hu
    rw [show a + (g a - a) = g a by abel] at this
    exact this.symm
end Formalism.L2.PairingIndexBounds.Eq.Mu
