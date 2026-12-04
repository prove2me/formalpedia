-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Frames_isFrame___085e7db61771
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:47.895171+00:00
-- url     : https://prove2.me/submissions/11ae3cbf-0b3e-4475-9df1-981c618831ec

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FunObj_colFrame_lt
import Theorems.hex_a5.hex_db.Thm_GlobalTheory_FunObj_colFrame_m
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_ChiGrid_colY_lt
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
attribute [local instance] borelKw
attribute [local instance] borelSpaceKw
open GlobalTheory.FunObj.Frames
variable {G : GridData L sc} (B : Frames G)
namespace GlobalTheory.FunObj.Frames
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) {i j : ℕ} (hi : i ≤ D.R.m) (hj : j ≤ D.R.m) :
    IsFrame (B.β i j) (G.Λ (.grid i j)) := by
  rcases i with _ | i
  · have key : ∀ (X Y : LSp D) (a : GL (Fin X.sp.rank) (Formalism.IndefR.Lev.EAf D)) (b : GL (Fin Y.sp.rank) (Formalism.IndefR.Lev.EAf D)),
        X = Y → HEq a b → IsFrame b Y.lat → IsFrame a X.lat := by
      rintro X _ a b rfl h h'
      rwa [eq_of_heq h]
    rcases hj.eq_or_lt with rfl | hj
    · exact key _ _ _ _ (colY_m L) (colFrame_m L) hL.βX.choose_spec.1
    · exact key _ _ _ _ (colY_lt L hj) (colFrame_lt L hj) (hL.βY j hj).choose_spec.1
  · exact B.isFrame (i + 1) j (by omega) hi hj
end GlobalTheory.FunObj.Frames
