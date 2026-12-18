-- Prove2me | solution 1 for GlobalTheory.T.stepCharacter_uniformizingIdele_mem_coeffField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:21.151965+00:00
-- url     : https://prove2.me/submissions/ef7d2152-01b0-45cf-b42a-3ac6dc80b35f

import Mathlib
import Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterUniformizingIdeleMemCoeffField
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterUniformizingIdeleMemCoeffFieldStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_b1.hex_80.Thm_GlobalTheory_TwV_Xc_MuLL_mu_mem_LL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => KIn t → ∀ v π, IsUnifAt J v π → ∀ j < D.R.m, ∃ r : D.what₂.LL, D.what₂.embLL r = S.muT (j + 1) π) := by
  first | exact @GlobalTheory.TwV.Xc.MuLL.mu_mem_LL | exact GlobalTheory.TwV.Xc.MuLL.mu_mem_LL | (intros; apply GlobalTheory.TwV.Xc.MuLL.mu_mem_LL <;> assumption)
end _root_.GlobalTheory.T
