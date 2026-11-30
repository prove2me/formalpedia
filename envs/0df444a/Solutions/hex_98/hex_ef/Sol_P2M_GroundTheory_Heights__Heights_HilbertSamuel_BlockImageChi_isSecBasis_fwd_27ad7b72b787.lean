-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasis_fwd_27ad7b72b787
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:25.290573+00:00
-- url     : https://prove2.me/submissions/62086f77-bd97-47c1-8e03-56b78eacc553

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_5c.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fwdQ_map_e695b0bd410b
import Theorems.hex_10.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_fwd_d572d9f448ef
import Theorems.hex_0a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_mapQ_a39759555329
import Theorems.hex_f2.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_fwd_fd10ad1cbd2f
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
theorem _root_.solution (h : IsBlockImage y k₀ M N x) {n s : ℕ} {b : Fin s → MvPolynomial (Σ k, ι k) ℚ}
    (hb : IsSecBasisM y k₀ n b) : IsSecBasis x n fun j => fwdQ k₀ N (b j) := by
  have hv : (fun j => aeval x (fwdQ k₀ N (b j))) = fun j => aeval y (b j) := by
    funext j
    obtain ⟨f, hf, hbf⟩ := hb.1 j
    rw [hbf, fwdQ_map, aeval_mapQ, aeval_mapQ, aeval_fwd h hf]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hbf⟩ := hb.1 j
    exact ⟨fwd k₀ N f, isHomogeneous_fwd k₀ N hf, by show fwdQ k₀ N (b j) = _; rw [hbf, fwdQ_map]⟩
  · show LinearIndependent ℤ fun j => aeval x (fwdQ k₀ N (b j))
    rw [hv]
    exact hb.2.1
  · show Submodule.span ℤ (Set.range fun j => aeval x (fwdQ k₀ N (b j))) = sec ℤ x n
    rw [hv]
    apply Submodule.toAddSubgroup_injective
    rw [hb.2.2, secM_eq h]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
