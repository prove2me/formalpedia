-- Prove2me | solution 1 for GlobalTheory.OrbAct.stab_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:42:34.246276+00:00
-- url     : https://prove2.me/submissions/08c2fe6e-87b9-47c5-b375-c54aa30a857b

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
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_89.hex_e9.Thm_GlobalTheory_MixPer_radX_le_stabX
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
open GlobalTheory GlobalTheory.OrbAct
variable {D : D7}
variable {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {W : HSp D} {x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E}

namespace GlobalTheory.OrbAct
theorem _root_.solution (hx : IsBase W x₀) (n : NFlag V d.e) :
    (∃ γ : (NFlagQ V d.e).prod (GQ W), act d hx γ (base hx) = base hx ∧ γ.1 = (n, 1)) ↔ n.1 ∈ GQ V ⊓ radX d := by
  obtain ⟨L, hLa⟩ := leftInv_rat hx
  constructor
  · rintro ⟨γ, hγ, e'⟩
    have h1 := (act_base_iff d hx γ).1 hγ
    rw [show γ.1.1 = n from congrArg Prod.fst e', show γ.1.2 = 1 from congrArg Prod.snd e', mt_one,
      Matrix.one_mul] at h1
    have hB : blockX d n.1 = 1 :=
      calc blockX d n.1 = ((rat L : Mx D ρ W.rank) ⬝ rat x₀) ⬝ blockX d n.1 := by rw [hLa, Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_assoc, h1, hLa]
    have hG : n.1 ∈ GQ V := by
      rw [← show γ.1.1 = n from congrArg Prod.fst e']
      exact Subgroup.mem_subgroupOf.1 ((Subgroup.mem_prod.1 γ.2).1 : γ.1.1 ∈ (GQ V).subgroupOf (NFlag V d.e))
    have hfix : mt V n.1 ⬝ d.jX = d.jX := by rw [mt_jX d n.2, hB, Matrix.mul_one]
    have hR : n.1 ∈ radX d := Subgroup.mem_inf.2 ⟨n.2, (mem_fixer.2 hfix : n.1 ∈ fixer V d.jX)⟩
    exact Subgroup.mem_inf.2 ⟨hG, hR⟩
  · intro hn
    obtain ⟨hG, hR⟩ := Subgroup.mem_inf.1 hn
    have hB : blockX d n.1 = 1 := blockX_of_fix d (radX_le_stabX d hR)
    refine ⟨⟨(n, 1), Subgroup.mem_prod.2
      ⟨(Subgroup.mem_subgroupOf.2 hG : n ∈ (GQ V).subgroupOf (NFlag V d.e)), one_mem _⟩⟩, ?_, rfl⟩
    refine (act_base_iff d hx _).2 ?_
    show rat x₀ ⬝ blockX d n.1 = mt W 1 ⬝ rat x₀
    rw [hB, mt_one, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.OrbAct
