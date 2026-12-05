-- Prove2me | solution 1 for GlobalTheory.ListDuality.listDuality_cpt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T14:56:48.325542+00:00
-- url     : https://prove2.me/submissions/c0819c50-3da1-4161-9462-1d892fca7ecd

import Mathlib
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
import Theorems.hex_94.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBF_pb_sizeStdCpt_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ListDuality
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
theorem _root_.solution (hRMF : Formalism.FourierDecayAlt.JC.RadialModuleForm) : Formalism.FourierDecayAlt.KB.SizeStdCpt := by
  first
  | exact Formalism.FourierDecayAlt.P.PBF.pb_sizeStdCpt_main
  | (intros; exact Formalism.FourierDecayAlt.P.PBF.pb_sizeStdCpt_main)
  | (apply Formalism.FourierDecayAlt.P.PBF.pb_sizeStdCpt_main <;> first | assumption | infer_instance)
