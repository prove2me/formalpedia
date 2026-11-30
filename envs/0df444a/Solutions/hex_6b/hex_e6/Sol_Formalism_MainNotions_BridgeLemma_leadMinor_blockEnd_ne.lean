-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.leadMinor_blockEnd_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:53:58.848471+00:00
-- url     : https://prove2.me/submissions/013af1db-a0e4-46cf-9520-28d2700fd61e

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Theorems.hex_b9.hex_13.Thm_Formalism_MainNotions_BridgeLemma_take_of_mem_blockEnds
import Theorems.hex_6f.hex_8a.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_e4aValue
import Theorems.hex_b7.hex_73.Thm_Formalism_MainNotions_BesselShellMomentBounds_leadMinorK_eq
import Theorems.hex_a0.hex_c4.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptMat_eq
import Theorems.hex_8f.hex_88.Thm_Formalism_MainNotions_BesselShellMomentBounds_toT_ne
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {i : ℕ} (p : Point ℂ i) (l : ℕ) (h : l ∈ ptBlockEnds p) (hl : l ≤ i) :
    leadMinor (ptMat p) l hl ≠ 0 := by
  obtain ⟨q, rfl⟩ := take_of_mem_blockEnds p l h
  have e : leadMinor (ptMat p) ((p.1.map Prod.snd).take q).sum hl =
      Formalism.HermitianLatticeCounting.ExpansionTerms.leadingPrincipalMinor (Formalism.HermitianLatticeCounting.ExpansionTerms.blockAntidiagonalMatrix (Formalism.MainNotions.BesselShellMomentBounds.toComp p) (Formalism.MainNotions.BesselShellMomentBounds.toT p))
        ((Formalism.MainNotions.BesselShellMomentBounds.toComp p).sizeUpTo q) := by
    rw [← Formalism.MainNotions.BesselShellMomentBounds.ptMat_eq]
    exact Formalism.MainNotions.BesselShellMomentBounds.leadMinorK_eq _ _ _
  rw [e, Formalism.HermitianLatticeCounting.Final.ExpansionTerms.e4aValue]
  refine Finset.prod_ne_zero_iff.2 (fun a _ => mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ?_))
  exact Formalism.MainNotions.BesselShellMomentBounds.toT_ne p a
end Formalism.MainNotions.BridgeLemma
