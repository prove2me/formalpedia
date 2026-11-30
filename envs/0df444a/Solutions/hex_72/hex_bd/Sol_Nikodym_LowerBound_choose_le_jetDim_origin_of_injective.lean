-- Prove2me | solution 1 for Nikodym.LowerBound.choose_le_jetDim_origin_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:57:31.855796+00:00
-- url     : https://prove2.me/submissions/6cadfa46-4e65-4ade-9eba-83b7f61d06ad

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Theorems.hex_ba.hex_a8.Thm_Nikodym_LowerBound_aeval_eq_zero_of_mem_sup_pow_idealOfVars
import Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin d) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hinj : Function.Injective
      (aeval (fun i ↦ Ideal.Quotient.mk (tangentIdeal I) (y i)) :
        MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K ⧸ tangentIdeal I))
    {r : ℕ} (hr : 1 ≤ r) : (r - 1 + s).choose s ≤ jetDim I 0 r := by
  set φ : restrictTotalDegree (Fin s) K (r - 1) →ₗ[K] JetSpace I 0 r :=
    (Ideal.Quotient.mkₐ K (jetIdeal I 0 r)).toLinearMap ∘ₗ (aeval y).toLinearMap ∘ₗ
      (restrictTotalDegree (Fin s) K (r - 1)).subtype with hφ
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    have hG' : aeval y (G : MvPolynomial (Fin s) K) ∈ I ⊔ idealOfVars (Fin d) K ^ r := by
      have h0 : Ideal.Quotient.mk (jetIdeal I 0 r) (aeval y (G : MvPolynomial (Fin s) K)) = 0 :=
        hG
      rw [Ideal.Quotient.eq_zero_iff_mem, jetIdeal, pointIdeal_zero] at h0
      exact h0
    have hdeg : (G : MvPolynomial (Fin s) K).totalDegree < r := by
      have := mem_restrictTotalDegree_iff.mp G.2
      omega
    exact Subtype.ext (aeval_eq_zero_of_mem_sup_pow_idealOfVars hy hinj hdeg hG')
  have := LinearMap.finrank_le_finrank_of_injective hφinj
  rwa [finrank_restrictTotalDegree] at this
end Nikodym.LowerBound
