-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_coeff_glue_prod_cdf6ba7c4bd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:43:37.375683+00:00
-- url     : https://prove2.me/submissions/e4c254d4-1dc2-405c-85c3-b0be19f08131

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Theorems.hex_e0.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_glue_injective_ca4f890cab15
import Theorems.hex_d6.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sum_mapDomain_sliceEmb_225fb68562c1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
theorem _root_.solution (r : Ψ → MvPolynomial (Fin N) ℚ) (d : Ψ → (Fin N →₀ ℕ)) :
    coeff (glue d) (∏ τ, rename (sliceEmb τ) (r τ)) = ∏ τ, coeff (d τ) (r τ) := by
  have h : ∀ τ, rename (sliceEmb τ) (r τ) =
      ∑ a ∈ (r τ).support, monomial (Finsupp.mapDomain (sliceEmb τ) a) (coeff a (r τ)) := by
    intro τ
    conv_lhs => rw [as_sum (r τ)]
    rw [map_sum]
    simp only [rename_monomial]
  simp_rw [h]
  rw [Finset.prod_univ_sum]
  simp_rw [← monomial_sum_prod, sum_mapDomain_sliceEmb, coeff_sum, coeff_monomial,
    glue_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [Fintype.mem_piFinset] at hd
    push Not at hd
    obtain ⟨τ, hτ⟩ := hd
    exact (Finset.prod_eq_zero (Finset.mem_univ τ) (notMem_support_iff.mp hτ)).symm
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
