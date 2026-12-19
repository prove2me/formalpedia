-- Prove2me | solution 2 for PositivityTheory.RgGu.NR.jmTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:33:07.451742+00:00
-- url     : https://prove2.me/submissions/7413d651-fd4b-441f-90e2-be4dad25f849

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_a6.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_JacquetModuleThetaTwist
import Theorems.hex_32.hex_ad.Thm_PositivityTheory_RgGu_NR_JmTh_jm_congr
import Theorems.hex_9c.hex_e1.Thm_PositivityTheory_RgGu_NR_JmTh_jacquet_module_theta_twist
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_10.hex_86.Thm_GlobalTheory_CompanionTheory_ThetaProd_dualRev_eq
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.CompanionTheory.ThetaProd
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open JmTh
namespace PositivityTheory.RgGu.NR
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GlobalTheory.BZSeg.JmTheta k := by
  intro N V _ _ π _ _ a b hd hd'
  have hA := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm
  have hGK : GKLocal k := GlobalTheory.T.local_langlands_of_irreducible_admissible hA
  rw [jacquet_module_theta_twist hA hGK ![a, b] hd π]
  refine jm_congr ?_ _ _ π
  rw [dualRev_eq hA]
  funext i
  fin_cases i <;> rfl
end PositivityTheory.RgGu.NR
