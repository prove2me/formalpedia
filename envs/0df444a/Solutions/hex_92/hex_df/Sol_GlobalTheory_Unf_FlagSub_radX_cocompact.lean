-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.radX_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:00:08.636437+00:00
-- url     : https://prove2.me/submissions/7bcfa35f-1f13-46cd-bee0-7df5a4219d6c

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_0e.hex_58.Thm_GlobalTheory_Unf_FlagSub_continuous_skPart
import Theorems.hex_00.hex_c4.Thm_GlobalTheory_Unf_FlagSub_skew_reduce
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_d8.hex_a9.Thm_GlobalTheory_MixModel_HypDec_continuous_nB
import Theorems.hex_0d.hex_d1.Thm_GlobalTheory_MixModel_HypDec_continuous_nC
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_MixModel_HypDec_nB_inv
import Theorems.hex_8a.hex_c0.Thm_GlobalTheory_MixModel_HypDec_nB_mem_GQ
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_MixModel_HypDec_nB_mul_nB
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nC_add
import Theorems.hex_42.hex_39.Thm_GlobalTheory_MixModel_HypDec_nC_mem_GQ
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_MixModel_HypDec_nC_mul_nB
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_MixPer_Decomp_mem_radX_iff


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
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlagSub
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
attribute [local instance] GlobalTheory.Unf.FlagSub.topRingAE
attribute [local instance] GlobalTheory.Unf.FlagSub.t2AE
attribute [local instance] GlobalTheory.Unf.FlagSub.topAddAE
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubVec
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubMx
attribute [local instance] GlobalTheory.Unf.FlagSub.t2Mx
attribute [local instance] GlobalTheory.Unf.FlagSub.topGrpGA
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution : ∃ K : Set (radX d), IsCompact K ∧
    ∀ m, ∃ γ ∈ (GQ V).subgroupOf (radX d), ∃ k ∈ K, m = γ * k := by
  obtain ⟨K0, hK0, hred⟩ := skew_reduce (D := D) (ρ := ρ)
  obtain ⟨-, -, -, -, -, Kb, hKb, hcov⟩ := lattice_Mx D ρ V₀.rank
  let f : Mx D ρ V₀.rank × Mx D ρ ρ → radX d := fun p =>
    ⟨d.nB p.1 * d.nC (skPart p.2), (GlobalTheory.MixPer.Decomp.mem_radX_iff d).2 ⟨_, _, rfl⟩⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((d.continuous_nB.comp continuous_fst).mul (d.continuous_nC.comp (continuous_skPart.comp continuous_snd))) _
  refine ⟨f '' (Kb ×ˢ K0), (hKb.prod hK0).image hf, fun m => ?_⟩
  obtain ⟨n, hn⟩ := m
  obtain ⟨b, c, rfl⟩ := (GlobalTheory.MixPer.Decomp.mem_radX_iff d).1 hn
  obtain ⟨β, hβ, hk⟩ := hcov b
  obtain ⟨s, hs, x, hx, hcs⟩ := hred (cComm V₀ β b + c)
  have hγ : d.nB (-β) * d.nC s ∈ radX d := (GlobalTheory.MixPer.Decomp.mem_radX_iff d).2 ⟨_, _, rfl⟩
  refine ⟨⟨_, hγ⟩, Subgroup.mem_subgroupOf.2 (mul_mem (d.nB_mem_GQ (neg_mem hβ)) (d.nC_mem_GQ hs)),
    f (β + b, x), ⟨(β + b, x), ⟨hk, hx⟩, rfl⟩, ?_⟩
  apply Subtype.ext
  change d.nB b * d.nC c = d.nB (-β) * d.nC s * (d.nB (β + b) * d.nC (skPart x))
  have e1 : d.nB b = d.nB (-β) * (d.nB (β + b) * d.nC (cComm V₀ β b)) := by
    rw [← d.nB_mul_nB, ← mul_assoc, ← d.nB_inv, inv_mul_cancel, one_mul]
  have e2 : d.nC (cComm V₀ β b) * d.nC c = d.nC s * d.nC (skPart x) := by
    rw [← d.nC_add, ← d.nC_add, hcs]
  rw [e1, mul_assoc, mul_assoc, e2, ← mul_assoc (d.nB (β + b)), ← d.nC_mul_nB (c := s) (b := β + b)]
  group
end GlobalTheory.Unf.FlagSub
