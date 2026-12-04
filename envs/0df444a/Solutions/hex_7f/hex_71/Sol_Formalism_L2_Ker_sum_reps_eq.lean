-- Prove2me | solution 1 for Formalism.L2.Ker.sum_reps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:44:31.235805+00:00
-- url     : https://prove2.me/submissions/30e808b0-7eb0-4f86-bb4b-cd0afe030674

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup V} {S S' : Finset V} (hS : IsReps Λ₁ Λ₂ S) (hS' : IsReps Λ₁ Λ₂ S') (g : V → ℂ)
    (hg : ∀ x ∈ Λ₂, ∀ m ∈ Λ₂, m ∈ Λ₁ → g (x + m) = g x) : ∑ x ∈ S, g x = ∑ x ∈ S', g x := by
  classical
  have hex : ∀ x ∈ S, ∃ x' ∈ S', x - x' ∈ Λ₁ := fun x hx => hS'.2.2 x (hS.1 x hx)
  choose! f hf hfd using hex
  refine Finset.sum_bij (fun x _ => f x) (fun x hx => hf x hx) ?_ ?_ ?_
  · intro x hx y hy hxy
    apply hS.2.1 x hx y hy
    have hxy' : f x = f y := hxy
    have : x - y = (x - f x) - (y - f y) := by rw [hxy']; abel
    rw [this]; exact Λ₁.sub_mem (hfd x hx) (hfd y hy)
  · intro x' hx'
    obtain ⟨x, hx, hd⟩ := hS.2.2 x' (hS'.1 x' hx')
    refine ⟨x, hx, ?_⟩
    apply hS'.2.1 (f x) (hf x hx) x' hx'
    have : f x - x' = -((x - f x) + (x' - x)) := by abel
    rw [this]; exact Λ₁.neg_mem (Λ₁.add_mem (hfd x hx) hd)
  · intro x hx
    have h1 : g x = g (f x + (x - f x)) := by congr 1; abel
    rw [h1]
    exact hg (f x) (hS'.1 _ (hf x hx)) (x - f x) (Λ₂.sub_mem (hS.1 x hx) (hS'.1 _ (hf x hx))) (hfd x hx)
end Formalism.L2.Ker
