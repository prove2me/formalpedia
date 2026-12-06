-- Prove2me | solution 2 for GlobalTheory.T.tateDual_deRham_and_filZero_dim_all
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T19:32:38.561396+00:00
-- url     : https://prove2.me/submissions/44217977-3308-4fd9-b505-636546220996

import Mathlib
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAllStatement
import Theorems.hex_a3.hex_4b.Thm_GlobalTheory_T_localSituation_adm8_forall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm8 D := by
  first
  | exact (fun D => (GlobalTheory.T.localSituation_adm8_forall D))
  | (intros; exact (fun D => (GlobalTheory.T.localSituation_adm8_forall D)))
  | (apply GlobalTheory.T.localSituation_adm8_forall <;> first | assumption | infer_instance)
