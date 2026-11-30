-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_stVol_mono_e022f513c4e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:29:01.274129+00:00
-- url     : https://prove2.me/submissions/2abd5d3c-ef90-4033-8519-97f616d3ffdb

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Theorems.hex_7c.hex_40.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_HHZ__cdc6331944e5
import Theorems.hex_f5.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_mono_fabf32d20af6
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A c' c : ℝ} (h1 : c' ≤ c) (h2 : 2 ≤ c + c')
    (h : VanishingOnXAndXPlus.TermVolumeSmallCellBound D large₂ X u u' C1 Y C' Cl Cg cb Cu cT CT C0 A c') :
    VanishingOnXAndXPlus.TermVolumeSmallCellBound D large₂ X u u' C1 Y C' Cl Cg cb Cu cT CT C0 A c := by
  unfold VanishingOnXAndXPlus.TermVolumeSmallCellBound UnitaryVolumeMass.stVol at h ⊢
  intro hH t ht hr
  refine (h hH t ht hr).trans ?_
  have mono := rows_HHZ_mono large₂ (Formalism.MainNotions.LocalModelPeriodLattices.rdE_pos D) h1 h2 (ZhatL (X.fl t) (X.fl' t))
  have o1 := rows_one_le_HHZ' D large₂ c' (ZhatL (X.fl t) (X.fl' t))
  have o2 := rows_one_le_HHZ' D large₂ c (ZhatL (X.fl t) (X.fl' t))
  have hr2 : (0 : ℝ) ≤ (D.R.rS : ℝ) ^ 2 := by positivity
  rcases le_total 0 c' with hc' | hc'
  · calc _ ≤ HHZ D large₂.sc.b c (ZhatL (X.fl t) (X.fl' t)) ^ (c' * (D.R.rS : ℝ) ^ 2) :=
          Real.rpow_le_rpow (by linarith) mono (mul_nonneg hc' hr2)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le o2 (mul_le_mul_of_nonneg_right h1 hr2)
  · calc _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos o1 (mul_nonpos_of_nonpos_of_nonneg hc' hr2)
      _ ≤ _ := Real.one_le_rpow o2 (mul_nonneg (by linarith) hr2)
end Formalism.MainNotions.BridgeLemma₂
