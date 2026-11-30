-- Prove2me | solution 1 for PositivityTheory.HtPt.Pflag.genNum_hsymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:59:58.825016+00:00
-- url     : https://prove2.me/submissions/5f2a3a16-5395-411e-ba9c-8d9a32696d8c

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinear
import Definitions.hex_bf.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariant
import Definitions.hex_71.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumProductExpansion
import Definitions.hex_e2.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinearSubst
import Definitions.hex_50.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HsymmDualRootsTrivNumZero
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
import Theorems.hex_28.hex_b0.Thm_PositivityTheory_HtPt_Pflag_count_idxList
import Theorems.hex_fc.hex_92.Thm_PositivityTheory_HtPt_Pflag_length_idxList
import Theorems.hex_d7.hex_2b.Thm_PositivityTheory_HtPt_Pflag_map_idxList
import Theorems.hex_1c.hex_90.Thm_PositivityTheory_HtPt_Pflag_prod_map_X
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Num_genNum_linear
import Theorems.hex_27.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Num_intNumL_perm_of_perm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pflag
variable (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
  [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F))
namespace PositivityTheory.HtPt.Pflag
theorem _root_.solution {N : ℕ} (x : Fin N → K → ℤ) (a : ℕ) (Q : List (K → ℤ)) :
    genNum F V x (hsymm (Fin N) ℝ a) Q =
      ((∑ α ∈ Finset.Nat.antidiagonalTuple N a, intNumL F V (rootList x α ++ Q) : ℤ) : ℝ) := by
  classical
  rw [hsymm, (genNum_linear F K ι (Fin N) V x Q).2.2.1]
  simp_rw [prod_map_X, (genNum_linear F K ι (Fin N) V x Q).2.2.2, one_mul]
  push_cast
  symm
  refine Finset.sum_bij'
    (fun α hα => (⟨(idxList α : Multiset (Fin N)), by
      rw [Multiset.coe_card, length_idxList, (Finset.Nat.mem_antidiagonalTuple.mp hα)]⟩ : Sym (Fin N) a))
    (fun s _ => fun i => (s : Multiset (Fin N)).count i) ?_ ?_ ?_ ?_ ?_
  · intro α _
    exact Finset.mem_univ _
  · intro s _
    rw [Finset.Nat.mem_antidiagonalTuple]
    rw [← Finset.sum_subset (Finset.subset_univ (s : Multiset (Fin N)).toFinset)]
    · rw [Multiset.toFinset_sum_count_eq]
      exact s.2
    · intro i _ hi
      simpa using hi
  · intro α _
    funext i
    simp [Multiset.coe_count, count_idxList]
  · intro s _
    apply Subtype.ext
    ext i
    simp [Multiset.coe_count, count_idxList]
  · intro α _
    rw [intNumL_perm_of_perm F K ι V (rootList x α ++ Q) _]
    apply List.Perm.append_right
    rw [← map_idxList]
    rw [← Multiset.coe_eq_coe]
    simp [classList, Multiset.toFinsupp_toMultiset]
end PositivityTheory.HtPt.Pflag
