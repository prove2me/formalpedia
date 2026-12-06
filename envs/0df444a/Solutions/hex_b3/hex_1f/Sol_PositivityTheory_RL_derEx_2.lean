-- Prove2me | solution 2 for PositivityTheory.RL.derEx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:38:11.559677+00:00
-- url     : https://prove2.me/submissions/04d0092e-c9a0-4d9e-9240-bc426856bec7

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_e5.hex_0a.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_NormIterComp
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Theorems.hex_1d.hex_81.Thm_GlobalTheory_T_archHeisenbergDerivatives_exist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix SchwartzMap LineDeriv
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL
open Der
theorem _root_.solution : GlobalTheory.RealLift.DerEx := by
  first
  | exact GlobalTheory.T.archHeisenbergDerivatives_exist
  | (intros; exact GlobalTheory.T.archHeisenbergDerivatives_exist)
  | (apply GlobalTheory.T.archHeisenbergDerivatives_exist <;> first | assumption | infer_instance)
