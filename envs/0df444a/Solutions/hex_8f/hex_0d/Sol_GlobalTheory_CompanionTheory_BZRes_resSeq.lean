-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZRes.resSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:15.393311+00:00
-- url     : https://prove2.me/submissions/c27db027-5f11-4b41-8c17-a0ba73a20391

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_98.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionConstructedFromDoubleCosetStatement
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionFromCompactDataStatement
import Definitions.hex_6c.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTransversalDoubleCosetStatement
import Definitions.hex_7c.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportInducedFunctionClosedStatement
import Definitions.hex_29.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquivStatement
import Definitions.hex_e7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquivStatement
import Definitions.hex_8c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDoubleCosetCriterionStatement
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterionStatement
import Definitions.hex_d1.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCellStatement
import Definitions.hex_f4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellStatement
import Definitions.hex_49.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicClosedStatement
import Definitions.hex_bf.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolicStatement
import Definitions.hex_cc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellInducingCharacterStatement
import Definitions.hex_c0.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellInducingCharacterStatement
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothParabolicInductionProductStatement
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Theorems.hex_9e.hex_fd.Thm_GlobalTheory_CompanionTheory_BZRes_cast_prod
import Theorems.hex_81.hex_fd.Thm_GlobalTheory_CompanionTheory_BZRes_mcast_prodGPn
import Theorems.hex_20.hex_b7.Thm_GlobalTheory_CompanionTheory_BZRes_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes
namespace GlobalTheory.CompanionTheory.BZRes
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ResSeq k := by
  intro k _ _ _ _ i j n hn π₁ π₂ s₁ s₂
  subst hn
  have h₀ : (i + 1) + (j + 1) = i + (j + 1) + 1 := by omega
  have h₁ : (i + 1) + j = i + (j + 1) := by omega
  have c := core i j h₀ h₁ π₁ π₂ s₁ s₂
  rw [cast_prod, mcast_prodGPn]
  exact c
end GlobalTheory.CompanionTheory.BZRes
