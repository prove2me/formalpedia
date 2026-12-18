-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.ordL_sub_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:41.45818+00:00
-- url     : https://prove2.me/submissions/aea923f0-2ee0-4e39-be3e-f40f78ab01f7

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_9f.hex_67.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_ordL_neg
import Theorems.hex_cf.hex_39.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_ordL_sub_of_lt
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
theorem _root_.solution {u v : L} (hu : u ≠ 0) (hv : v ≠ 0) (h : ordL u ≠ ordL v) :
    ordL (u - v) = min (ordL u) (ordL v) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [ordL_sub_of_lt hu hv h', min_eq_left h'.le]
  · rw [← neg_sub, ordL_neg, ordL_sub_of_lt hv hu h', min_eq_right h'.le]
end PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
