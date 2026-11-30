-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasisM_back_b446cfb1178f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:22.944974+00:00
-- url     : https://prove2.me/submissions/17d8bb53-f100-4d40-a118-51433e377ef5

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_5f.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_backQ_map_d9827a08def4
import Theorems.hex_d8.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isMultiHomog_back_321550519b5b
import Theorems.hex_0a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_mapQ_a39759555329
import Theorems.hex_f7.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_back_f318c9a4255d
import Theorems.hex_a6.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_secM_eq_c87f2a04592b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ} {N : Matrix (ι k₀) (Ix (Fin r)) ℤ}
  {x : Ix (Fin r) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
theorem _root_.solution (h : IsBlockImage y k₀ M N x) {n s : ℕ} {b : Fin s → MvPolynomial (Ix (Fin r)) ℚ}
    (hb : IsSecBasis x n b) : IsSecBasisM y k₀ n fun j => backQ k₀ M (b j) := by
  have hv : (fun j => aeval y (backQ k₀ M (b j))) = fun j => aeval x (b j) := by
    funext j
    obtain ⟨f, hf, hbf⟩ := hb.1 j
    rw [hbf, backQ_map, aeval_mapQ, aeval_mapQ, aeval_back h]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hbf⟩ := hb.1 j
    exact ⟨back k₀ M f, isMultiHomog_back k₀ M hf, by show backQ k₀ M (b j) = _; rw [hbf, backQ_map]⟩
  · show LinearIndependent ℤ fun j => aeval y (backQ k₀ M (b j))
    rw [hv]
    exact hb.2.1
  · show (Submodule.span ℤ (Set.range fun j => aeval y (backQ k₀ M (b j)))).toAddSubgroup = _
    rw [hv, hb.2.2, secM_eq h]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
