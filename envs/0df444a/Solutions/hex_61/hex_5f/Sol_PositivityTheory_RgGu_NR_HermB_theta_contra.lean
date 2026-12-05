-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.HermB.theta_contra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:53:47.642493+00:00
-- url     : https://prove2.me/submissions/dcd1f7b6-cd9b-41ba-9de6-7ba6f9d0fa0b

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_51.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverseStatement
import Definitions.hex_b8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFree
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_61.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ThetaContra
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_CompanionTheory_LSocle_comp_thetaW_thetaW
import Theorems.hex_a9.hex_7c.Thm_GlobalTheory_CompanionTheory_LSocle_equiv_contra_comp_thetaW
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil Zc Zc.Cos
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.HermB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgGu.NR.HermB
theorem _root_.solution (hGK : GKLocal k) {N : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GL (Fin N) k) W) (hs : IsSmooth π) (hi : π.IsIrreducible) :
    Nonempty (Representation.Equiv (π.comp (thetaW k N)) (contra π)) := by
  have E := GlobalTheory.CompanionTheory.LSocle.equiv_contra_comp_thetaW hGK (π.comp (thetaW k N))
    (by rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW π]; exact hs) (by rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW π]; exact hi)
  rwa [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW π] at E
end PositivityTheory.RgGu.NR.HermB
