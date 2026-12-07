-- Prove2me | solution 2 for GlobalTheory.HatNF.WordL.io_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:37:25.922899+00:00
-- url     : https://prove2.me/submissions/d7e19fb6-17fe-47a2-b197-d145a24590a2

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWordStatement
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpan
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_b4.hex_5f.Thm_Formalism_FourierDecayAlt_P_Fr3_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_b6.hex_42.Thm_Formalism_FourierDecayAlt_P_Wd6_io_mul
import Theorems.hex_74.hex_d5.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.WordL
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {S : Type} [Fintype S] [DecidableEq S]
theorem solution (a b : A) : (io (a * b) : SlopeTestRemainingChoices S A) = io a * io b := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
