-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchUnit.lone_toSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:05:07.822875+00:00
-- url     : https://prove2.me/submissions/6aa4d834-0bcc-4f85-b4c6-57857aaf1f71

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_d3.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_fb.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermHeckeFormula
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_70.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingUnitOf
import Theorems.hex_0e.hex_a9.Thm_GlobalTheory_CompanionTheory_MatchUnit_val_toSub
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_19.hex_1e.Thm_GlobalTheory_CompanionTheory_UnitaryWord_lone_KL
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchUnit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.MatchUnit
theorem _root_.solution {w : Pl E} (hU : UL n w = ⊤) (y : GLw n w) :
    lone (KL n w) (toSub (UL n w) y) = if y ∈ GlobalTheory.LFun.KGL w n then 1 else 0 := by
  rw [GlobalTheory.CompanionTheory.UnitaryWord.lone_KL]
  unfold GlobalTheory.CompanionTheory.UnitaryWord.unitFn
  by_cases hy : y ∈ GlobalTheory.LFun.KGL w n
  · have : toSub (UL n w) y ∈ (KL n w : Set (UL n w)) := by
      show toSub (UL n w) y ∈ KL n w
      rw [KL, Subgroup.mem_subgroupOf, val_toSub hU]
      exact hy
    rw [if_pos hy, Set.indicator_of_mem this]
    rfl
  · have : toSub (UL n w) y ∉ (KL n w : Set (UL n w)) := by
      intro h'
      have h'' : toSub (UL n w) y ∈ KL n w := h'
      rw [KL, Subgroup.mem_subgroupOf, val_toSub hU] at h''
      exact hy h''
    rw [if_neg hy, Set.indicator_of_notMem this]
end GlobalTheory.CompanionTheory.MatchUnit
