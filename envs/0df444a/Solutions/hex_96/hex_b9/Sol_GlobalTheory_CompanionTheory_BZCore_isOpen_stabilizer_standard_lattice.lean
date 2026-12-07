-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.isOpen_stabilizer_standard_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:38.446791+00:00
-- url     : https://prove2.me/submissions/5fc04df8-cf06-42be-b4fb-49cd0fde527f

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_91.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenStandardLatticeStabilizer
import Theorems.hex_f3.hex_a3.Thm_GlobalTheory_CompanionTheory_BZCore_isOpen_preserve_standard_lattice
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_87.hex_6a.Thm_GlobalTheory_CompanionTheory_BZCore_COSub_mem_act
import Theorems.hex_b5.hex_8d.Thm_GlobalTheory_CompanionTheory_BZCore_COSub_mulVec_mem_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore
namespace GlobalTheory.CompanionTheory.BZCore
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {d : ℕ} :
    IsOpen {g : GL (Fin d) k | (lat0 : COSub k d).act g = lat0} := by
  have h1 := isOpen_preserve_standard_lattice (k := k) (d := d)
  have h2 := h1.preimage (continuous_inv (G := GL (Fin d) k))
  convert h1.inter h2 using 1
  ext g
  constructor
  · intro hg
    have hg' : (lat0 : COSub k d).act g = lat0 := hg
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have := (COSub.mulVec_mem_act (L := (lat0 : COSub k d)) g (y := y)).2 hy
      rwa [hg'] at this
    · have hy' : y ∈ ((lat0 : COSub k d).act g).sub := by rwa [hg']
      exact COSub.mem_act.1 hy'
  · rintro ⟨ha, hb⟩
    refine COSub.ext (AddSubgroup.ext fun y => ?_)
    rw [COSub.mem_act]
    refine ⟨fun hy => ?_, fun hy => hb y hy⟩
    have := ha _ hy
    rwa [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at this
end GlobalTheory.CompanionTheory.BZCore
