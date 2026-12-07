-- Prove2me | solution 1 for GlobalTheory.Layers.rat_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:46.083603+00:00
-- url     : https://prove2.me/submissions/3fedc162-2907-4042-913f-077f6aaa00b1

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittFlagUnipotentFixerFundamentalDomainLayers
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_MixModel_HypDec_nB_j0
import Theorems.hex_8a.hex_c0.Thm_GlobalTheory_MixModel_HypDec_nB_mem_GQ
import Theorems.hex_40.hex_91.Thm_GlobalTheory_MixModel_HypDec_nC_j0
import Theorems.hex_34.hex_cd.Thm_GlobalTheory_MixModel_HypDec_nC_jY
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Layers
variable {D : D7}
namespace GlobalTheory.Layers
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {b : Mx D ρ S₀.rank} {c : skewA D ρ}
    (h : d.nB b * d.nC c ∈ GQ S) : b ∈ ratMx D ρ S₀.rank ∧ c.1 ∈ ratMx D ρ ρ := by
  have hm := (mem_GQ_iff S _).1 h
  have hb : b ∈ ratMx D ρ S₀.rank := by
    have e1 : d.pX ⬝ (mt S (d.nB b * d.nC c) ⬝ d.j0) = b := by
      rw [mt_mul, Matrix.mul_assoc, d.nC_j0, d.nB_j0, Matrix.mul_add, d.pX_j0, ← Matrix.mul_assoc, d.pX_jX,
        Matrix.one_mul, zero_add]
    rw [← e1]
    exact ratMx_mul (rat_mem _) (ratMx_mul hm (rat_mem _))
  refine ⟨hb, ?_⟩
  have hc : d.nC c ∈ GQ S := by
    have := mul_mem (inv_mem (d.nB_mem_GQ hb)) h
    rwa [inv_mul_cancel_left] at this
  have hm2 := (mem_GQ_iff S _).1 hc
  have e2 : d.pX ⬝ (mt S (d.nC c) ⬝ d.jY) = c.1 := by
    rw [d.nC_jY, Matrix.mul_add, d.pX_jY, ← Matrix.mul_assoc, d.pX_jX, Matrix.one_mul, zero_add]
  rw [← e2]
  exact ratMx_mul (rat_mem _) (ratMx_mul hm2 (rat_mem _))
end GlobalTheory.Layers
