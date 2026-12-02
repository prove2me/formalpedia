-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_hodge_term_of_iso_e4dda5729cae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:57:58.853734+00:00
-- url     : https://prove2.me/submissions/0b9e91e0-adba-4d26-8a08-a216fe28db7b

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Theorems.hex_72.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_sum_coord_of_iso_8fc5614ec808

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)
namespace GroundTheory.Heights₂.Heights.NineStatements.HermDatum
theorem _root_.solution (hj : j ≤ N) {P : Matrix (Fin N) (Fin N) ℂ} (τ : Ψ)
    (hP : Pᴴ * A.H.map (A.emb τ) * P = signMat N j) {x y : Fin N → Em}
    (hxy : hermForm Em A.H x y = 0) :
    2 * ‖A.emb τ A.ξ‖ *
        (∑ a, conj ((P⁻¹ *ᵥ fun b => A.emb τ (x b)) a) * (P⁻¹ *ᵥ fun b => A.emb τ (y b)) a).re =
      2 * (∑ c, conj (A.lieComp hj P τ x c) * A.lieComp hj P τ y c).re := by
  rw [A.sum_coord_of_iso hj τ hP hxy]
  have hr : (Real.sqrt (2 * ‖A.emb τ A.ξ‖) : ℂ) * (Real.sqrt (2 * ‖A.emb τ A.ξ‖) : ℂ) =
      ((2 * ‖A.emb τ A.ξ‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hs : ∑ c, conj (A.lieComp hj P τ x c) * A.lieComp hj P τ y c =
      ((2 * ‖A.emb τ A.ξ‖ : ℝ) : ℂ) * ∑ c : Fin (N - j),
        conj ((P⁻¹ *ᵥ fun b => A.emb τ (x b)) (tailIdx hj c)) *
          (P⁻¹ *ᵥ fun b => A.emb τ (y b)) (tailIdx hj c) := by
    rw [Finset.mul_sum, ← hr]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [lieComp, map_mul, Complex.conj_ofReal]
    ring
  rw [hs, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring
end GroundTheory.Heights₂.Heights.NineStatements.HermDatum
