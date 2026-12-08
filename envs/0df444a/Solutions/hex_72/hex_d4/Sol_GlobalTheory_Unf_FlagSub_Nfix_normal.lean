-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.Nfix_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:22:47.783852+00:00
-- url     : https://prove2.me/submissions/94c987ea-3a8b-4d84-8ff4-84f08bc25c80

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_e8.hex_cf.Thm_GlobalTheory_Unf_FlagSub_flag_jX
import Theorems.hex_d1.hex_50.Thm_GlobalTheory_Unf_FlagSub_mem_Nfix_iff
import Theorems.hex_b6.hex_95.Thm_GlobalTheory_Unf_FlagSub_Nfix_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlagSub
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
attribute [local instance] GlobalTheory.Unf.FlagSub.topRingAE
attribute [local instance] GlobalTheory.Unf.FlagSub.t2AE
attribute [local instance] GlobalTheory.Unf.FlagSub.topAddAE
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubVec
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubMx
attribute [local instance] GlobalTheory.Unf.FlagSub.t2Mx
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution (j : Fin ρ) : ((Nfix d j).subgroupOf (flagN d)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (Nfix_le d j)]
  intro h k hh hk
  obtain ⟨hh1, hh2⟩ := (mem_Nfix_iff d h j).1 hh
  refine (mem_Nfix_iff d _ j).2 ⟨mul_mem (mul_mem hk hh1) (inv_mem hk), fun i hi r => ?_⟩
  obtain ⟨u, hu, hku⟩ := flag_jX d (inv_mem hk)
  have hcol : ∀ s, ((mt V h ⬝ d.jX) ⬝ u.1) s i = (d.jX ⬝ u.1) s i := by
    intro s
    rw [Matrix.mul_apply (M := mt V h ⬝ d.jX), Matrix.mul_apply (M := d.jX)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ≤ i
    · rw [hh2 l (hl.trans hi) s]
    · rw [(hu l i).1 (not_le.1 hl), mul_zero, mul_zero]
  have e : mt V (k * h * k⁻¹) ⬝ d.jX = mt V k ⬝ ((mt V h ⬝ d.jX) ⬝ u.1) := by
    rw [mt_mul, mt_mul, Matrix.mul_assoc, Matrix.mul_assoc, hku, Matrix.mul_assoc]
  have e2 : mt V k ⬝ (d.jX ⬝ u.1) = d.jX := by
    rw [← hku, ← Matrix.mul_assoc, ← mt_mul, mul_inv_cancel, mt_one, Matrix.one_mul]
  rw [e]
  conv_rhs => rw [← e2]
  rw [Matrix.mul_apply (M := mt V k), Matrix.mul_apply (M := mt V k)]
  exact Finset.sum_congr rfl fun s _ => by rw [hcol s]
end GlobalTheory.Unf.FlagSub
