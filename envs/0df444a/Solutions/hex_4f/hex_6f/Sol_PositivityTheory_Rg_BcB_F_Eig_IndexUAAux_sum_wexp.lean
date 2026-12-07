-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.sum_wexp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:51.137206+00:00
-- url     : https://prove2.me/submissions/492f983d-1a06-436e-8a0a-b022e45a6724

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_16.hex_f1.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_wexp_castLE
import Theorems.hex_af.hex_d5.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_wexp_nonneg
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_BorelUMod_sum_half
import Theorems.hex_82.hex_22.Thm_GlobalTheory_BorelUMod_sum_upPairs
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution {l : Fin (n / 2) → ℤ} (hl : Cone l) :
    ((∑ p ∈ upPairs n, (wexp n l p.1 - wexp n l p.2).toNat : ℕ) : ℤ) =
      2 * ∑ i : Fin (n / 2), (((n : ℤ) - 1 - 2 * (i : ℕ)) * l i) := by
  rw [Nat.cast_sum]
  have h1 : ∀ p ∈ upPairs n, (((wexp n l p.1 - wexp n l p.2).toNat : ℕ) : ℤ) =
      wexp n l p.1 - wexp n l p.2 := by
    intro p hp
    have hp' : p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := hp
    exact Int.toNat_of_nonneg (wexp_nonneg hl (Finset.mem_filter.1 hp').2)
  rw [Finset.sum_congr rfl h1, sum_upPairs, sum_half _ (wexp_rev l)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wexp_castLE]
  ring
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
