-- Prove2me | solution 1 for PositivityTheory.ThKCT.rho_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:18.028235+00:00
-- url     : https://prove2.me/submissions/5e075401-8c1a-4654-be22-ba881b7c2116

import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Theorems.hex_48.hex_47.Thm_PositivityTheory_ThKCT_rho_rho
import Theorems.hex_96.hex_d3.Thm_PositivityTheory_ThKCT_form_anti
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {R : Type} [CommRing R] [Invertible (2 : R)] {V : Type} [AddCommGroup V] [Module R V] {B : V → V → R} {κ : Type}
  [Fintype κ] (d : Darboux B κ) (ψ : AddChar R ℂ)
namespace PositivityTheory.ThKCT
theorem _root_.solution (a b : V) (Φ : (κ → R) → ℂ) : d.rho ψ a (d.rho ψ b Φ) = ψ (B a b) • d.rho ψ b (d.rho ψ a Φ) := by
  rw [rho_rho, rho_rho, smul_smul, ← AddChar.map_add_eq_mul, form_anti d a b, add_comm b a]
  congr 2
  have h : ⅟(2 : R) * 2 = 1 := invOf_mul_self _
  linear_combination (B a b) * h
end PositivityTheory.ThKCT
