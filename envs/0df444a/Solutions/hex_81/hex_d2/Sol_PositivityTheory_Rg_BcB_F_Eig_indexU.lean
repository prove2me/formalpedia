-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.indexU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:29:20.634333+00:00
-- url     : https://prove2.me/submissions/39fb7d3d-78ce-40a3-8b34-6c4333076299

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_15.hex_95.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_wexp_anti
import Theorems.hex_af.hex_d5.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_wexp_nonneg
import Theorems.hex_c3.hex_8e.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_ordL_zpow
import Theorems.hex_6b.hex_fe.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_step1
import Theorems.hex_21.hex_4d.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_step3
import Theorems.hex_be.hex_3b.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_step2
import Theorems.hex_4f.hex_6f.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_sum_wexp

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open IndexUAAux
namespace PositivityTheory.Rg.BcB.F.Eig
theorem _root_.solution : IndexU := by
  intro L _ _ _ ϖ σ q n hU l hl t ht
  have hdiag : PositivityTheory.SphericalProduct.IsDiagM (t : GL (Fin n) L) := fun i j hij => by
    show ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0
    rw [ht, Matrix.diagonal_apply_ne _ hij]
  have hdom : ∀ i j : Fin n, i ≤ j → ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j) ≤
      ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) := by
    intro i j hij
    rw [ht, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ordL_zpow hU, ordL_zpow hU]
    exact wexp_anti hl hij
  rw [step1 hU t hdiag hdom, step2 hU hl t ht,
    step3 hU (isWeight_wexp l) (fun i j hij => wexp_nonneg hl hij), Nat.cast_pow, ← sum_wexp hl,
    Int.toNat_natCast]
end PositivityTheory.Rg.BcB.F.Eig
