-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_swap_mem_2963423d4216
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:13.0107+00:00
-- url     : https://prove2.me/submissions/e7cd824f-c757-4044-8565-49e9c1f04acf

import Mathlib
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Theorems.hex_9d.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_sum_boole_block_978ac4e4eea4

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K] [∀ k, DecidableEq (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
theorem _root_.solution {a : K → ℕ} (μ : Mono ι a) (k : K) (i₀ i : ι k) (h : μ.1 ⟨k, i₀⟩ ≠ 0) (k' : K) :
    ∑ i', swap μ.1 ⟨k, i₀⟩ ⟨k, i⟩ ⟨k', i'⟩ = a k' := by
  unfold swap
  rw [Finset.sum_tsub_distrib, Finset.sum_add_distrib, μ.2 k', sum_boole_block, sum_boole_block,
    Nat.add_sub_cancel]
  intro i' _
  by_cases hq : (⟨k, i₀⟩ : Σ k, ι k) = ⟨k', i'⟩
  · cases hq
    rw [if_pos rfl]
    omega
  · rw [if_neg hq]
    exact Nat.zero_le _
end GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
