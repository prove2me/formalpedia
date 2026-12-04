-- Prove2me | solution 1 for GlobalTheory.ChainOnto.chainPar_twist_chT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T19:05:07.57356+00:00
-- url     : https://prove2.me/submissions/d1ad6f47-8d72-4836-adf9-03947c73b420

import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainHeckeParameterTwistNextTargetChar
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_ChainOnto_ParClosed_chT_succ
import Theorems.hex_ed.hex_54.Thm_GlobalTheory_ChainOnto_ParClosed_twist_sum
import Theorems.hex_32.hex_6d.Thm_GlobalTheory_ChainOnto_ParClosed_chainPar_closed
import Theorems.hex_a9.hex_27.Thm_GlobalTheory_ChainOnto_ParClosed_twist_vf
import Theorems.hex_aa.hex_73.Thm_GlobalTheory_ChainOnto_ParClosed_vf_quot
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_86.hex_1b.Thm_GlobalTheory_LFun_twist_add
import Theorems.hex_a3.hex_42.Thm_GlobalTheory_LFun_twist_segFam
import Theorems.hex_16.hex_4e.Thm_GlobalTheory_LFun_twist_twist
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.ChainOnto.ParClosed
namespace GlobalTheory.ChainOnto
theorem _root_.solution : ∀ (D : D7) (c : Com D) (B : GlobalTheory.LFun.Fam D.host.E) (k : ℕ),
    GlobalTheory.LFun.twist (chainPar c B k) (GlobalTheory.LFun.val (F := D.host.F) (c.chT (k + 1)))⁻¹ =
      GlobalTheory.LFun.twist B (GlobalTheory.LFun.val (F := D.host.F) (c.μ (k + 1)))⁻¹ +
        ∑ i ∈ Finset.Icc 1 k, GlobalTheory.LFun.segFam (GlobalTheory.LFun.val (F := D.host.F) (c.μ i * (c.μ (k + 1))⁻¹)) D.R.t := by
  intro D c B k
  change GlobalTheory.LFun.twist (chainPar c B k) (vf (c.chT (k + 1)))⁻¹ =
    GlobalTheory.LFun.twist B (vf (c.μ (k + 1)))⁻¹ + ∑ i ∈ Finset.Icc 1 k, GlobalTheory.LFun.segFam (vf (c.μ i * (c.μ (k + 1))⁻¹)) D.R.t
  rw [chainPar_closed, GlobalTheory.LFun.twist_twist, chT_succ, twist_vf, GlobalTheory.LFun.twist_add, twist_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GlobalTheory.LFun.twist_segFam, vf_quot]
end GlobalTheory.ChainOnto
