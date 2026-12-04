-- Prove2me | solution 1 for GlobalTheory.FrobDescent.Hinf_le_GK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:42.231102+00:00
-- url     : https://prove2.me/submissions/26f52c00-32d0-47a3-b76d-404edd526240

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a5.hex_e0.Thm_GlobalTheory_Decompl_Near_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrobDescent
theorem _root_.solution {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) : Hinf K ≤ GK K := by
  refine IntermediateField.fixingSubgroup_antitone (h.2.2.1.trans ?_)
  refine sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ ?_) _
  exact fun x hx => ⟨s, hx⟩
end GlobalTheory.FrobDescent
