-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolOrdW.absV_alp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:41:37.602748+00:00
-- url     : https://prove2.me/submissions/aaa5c59e-d641-4cd5-8d9e-d5835eb8205f

import Mathlib
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_6b.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdA
import Theorems.hex_4b.hex_02.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_one
import Theorems.hex_1f.hex_53.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_pos
import Theorems.hex_50.hex_2b.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_inv
import Theorems.hex_a7.hex_18.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_pow
import Theorems.hex_fd.hex_b0.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_dV_ne_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolOrdW
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolOrdW
theorem _root_.solution (r : ℕ) (i : Fin (r + 1)) :
    absV v (alp v r i) = absV v (dV v) ^ (-((r : ℝ) - ((i : ℕ) : ℝ))) := by
  have hd := absV_pos v (dV_ne_zero v)
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.2
  unfold alp
  split_ifs with h
  · rw [absV_pow, absV_inv v (dV_ne_zero v), ← Nat.cast_sub hi, Real.rpow_neg hd.le, Real.rpow_natCast,
      inv_pow]
  · have : (i : ℕ) = r := le_antisymm hi (not_lt.mp h)
    rw [absV_one, this, sub_self, neg_zero, Real.rpow_zero]
end Formalism.L2.SG.Pf.NcVal.VolOrdW
