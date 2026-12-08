-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TupModel.valLastX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:08:33.013782+00:00
-- url     : https://prove2.me/submissions/896abb5a-17af-4736-9bfc-f89c20ce3060

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepVanOfStepX
import Theorems.hex_7b.hex_fc.Thm_P2M_GlobalTheory_SeeSaw_TupModel_vol___1728df965507
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_SeeSaw_TupModel_vol_F
import Theorems.hex_7b.hex_66.Thm_GlobalTheory_SeeSaw_TupModel_trc_single
import Theorems.hex_d0.hex_78.Thm_GlobalTheory_SeeSaw_TupModel_trc_one
import Theorems.hex_c6.hex_2e.Thm_GlobalTheory_SeeSaw_TupModel_two_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TupModel
variable {D : D7} {u : D.what₂.Word}
variable (d : Dat D u) (hb : d.Base)
namespace GlobalTheory.SeeSaw.TupModel
theorem _root_.solution (h : d.ValLastS) : ValLastX fun _ : Unit => tup d hb := by
  intro j hj P₁ P₂
  obtain ⟨C, hC, h⟩ := h j hj P₁ P₂
  refine ⟨C, hC, fun _ ψ hψ y F v => ?_⟩
  have e := h ψ hψ y F v
  rw [← vol_μ d hb (j := j + 1) (by omega), ← vol_F d hb (j := j + 1) (by omega)] at e
  unfold Tup.perF Tup.perT
  rw [Fintype.sum_unique, Fintype.sum_unique, trc_single, trc_one, one_mul, two_eq]
  exact e
end GlobalTheory.SeeSaw.TupModel
