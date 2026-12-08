-- Prove2me | solution 1 for GlobalTheory.OrbAct.stab_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:41:25.47146+00:00
-- url     : https://prove2.me/submissions/5868cd7f-53a9-4715-9ea8-b76e41b7f335

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFramesSameGramOneUnitaryOrbitStatement
import Definitions.hex_49.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnitaryOrbitActionTransitiveWithStabilizer
import Theorems.hex_47.hex_92.Thm_GlobalTheory_OrbAct_act_base_iff
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_OrbAct_leftInv_rat
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_0e.hex_c8.Thm_GlobalTheory_MixModel_HypDec_levi_mem_GQ
import Theorems.hex_a0.hex_59.Thm_GlobalTheory_MixModel_HypDec_nB_zero
import Theorems.hex_a6.hex_07.Thm_GlobalTheory_MixModel_HypDec_nC_zero
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_1c.hex_60.Thm_GlobalTheory_MixPer_blockX_levi
import Theorems.hex_49.hex_88.Thm_GlobalTheory_MixPer_flag_jacobi_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.OrbAct
variable {D : D7}
variable {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {W : HSp D} {x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E}

namespace GlobalTheory.OrbAct
theorem _root_.solution (hx : IsBase W x₀) (h : GA D W) :
    (∃ γ : (NFlagQ V d.e).prod (GQ W), act d hx γ (base hx) = base hx ∧ γ.1.2 = h) ↔ h ∈ GQ W ⊓ Rgrp W (rat x₀) := by
  obtain ⟨L, hLa⟩ := leftInv_rat hx
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have h1 := (act_base_iff d hx γ).1 hγ
    obtain ⟨u, hu, hb, -⟩ := blockX_spec d γ.1.1.2
    exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_prod.1 γ.2).2, u, hu, h1.symm.trans (by rw [hb])⟩
  · intro hh
    obtain ⟨hG, u, hu, hR⟩ := Subgroup.mem_inf.1 hh
    have hu1 : u.1 ∈ ratMx D ρ ρ := by
      have e : u.1 = (rat L : Mx D ρ W.rank) ⬝ (mt W h ⬝ rat x₀) := by
        rw [hR, ← Matrix.mul_assoc, hLa, Matrix.one_mul]
      rw [e]
      exact ratMx_mul (rat_mem L) (ratMx_mul ((mem_GQ_iff W h).1 hG) (rat_mem x₀))
    have hR' : mt W h⁻¹ ⬝ rat x₀ = rat x₀ ⬝ (u⁻¹).1 := by
      calc mt W h⁻¹ ⬝ rat x₀ = mt W h⁻¹ ⬝ (rat x₀ ⬝ u.1) ⬝ (u⁻¹).1 := by
            rw [Matrix.mul_assoc (mt W h⁻¹), Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.mul_one]
        _ = rat x₀ ⬝ (u⁻¹).1 := by rw [← hR, ← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul]
    have hu2 : (u⁻¹).1 ∈ ratMx D ρ ρ := by
      have e : (u⁻¹).1 = (rat L : Mx D ρ W.rank) ⬝ (mt W h⁻¹ ⬝ rat x₀) := by
        rw [hR', ← Matrix.mul_assoc, hLa, Matrix.one_mul]
      rw [e]
      exact ratMx_mul (rat_mem L) (ratMx_mul ((mem_GQ_iff W h⁻¹).1 (inv_mem hG)) (rat_mem x₀))
    have hlevi : d.levi u ∈ flagN d := ((flag_jacobi_structure D V V₀ ρ d).1 _).2
      ⟨u, hu, 0, 0, by rw [d.nB_zero, d.nC_zero, mul_one, mul_one]⟩
    have hQ : d.levi u ∈ GQ V := d.levi_mem_GQ hu1 hu2
    refine ⟨⟨(⟨d.levi u, hlevi⟩, h), Subgroup.mem_prod.2
      ⟨(Subgroup.mem_subgroupOf.2 hQ : (⟨d.levi u, hlevi⟩ : NFlag V d.e) ∈ (GQ V).subgroupOf (NFlag V d.e)), hG⟩⟩,
      ?_, rfl⟩
    refine (act_base_iff d hx _).2 ?_
    show rat x₀ ⬝ blockX d (d.levi u) = mt W h ⬝ rat x₀
    rw [blockX_levi, hR]
end GlobalTheory.OrbAct
