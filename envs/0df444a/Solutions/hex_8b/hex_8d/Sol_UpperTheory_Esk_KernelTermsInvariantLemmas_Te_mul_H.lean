-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.Te_mul_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:46:42.871052+00:00
-- url     : https://prove2.me/submissions/e3b51781-b64a-4c21-a1cf-14252c693170

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_b4.hex_75.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_ee_mul_right
import Theorems.hex_95.hex_72.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_ee_inv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (a : ι → Gf) (hG : D.Good a) (γ : GL (Fin 2) F) (x : Gf) (h : D.H) :
    D.Te a γ (x * h) = D.Te a γ x := by
  have hf : ∀ (y : Gf) (h' : D.H), D.ee ((x⁻¹ * (D.j γ)⁻¹ * x) * (y * h')) = D.χ h' * D.ee ((x⁻¹ * (D.j γ)⁻¹ * x) * y) := by
    intro y h'
    rw [← mul_assoc]
    exact (ee_mul_right D _ _).trans (mul_comm _ _)
  have key := hG (fun y => D.ee ((x⁻¹ * (D.j γ)⁻¹ * x) * y)) hf 1 h
  simp only [one_mul] at key
  unfold Dat.Te
  have e1 : ∀ i, (x * h)⁻¹ * (D.j γ)⁻¹ * (x * h) * a i =
      ((h : Gf))⁻¹ * ((x⁻¹ * (D.j γ)⁻¹ * x) * ((h : Gf) * a i)) := by
    intro i; group
  simp only [e1, ee_inv_mul, ← Finset.mul_sum]
  rw [key, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
end UpperTheory.Esk.KernelTermsInvariantLemmas
