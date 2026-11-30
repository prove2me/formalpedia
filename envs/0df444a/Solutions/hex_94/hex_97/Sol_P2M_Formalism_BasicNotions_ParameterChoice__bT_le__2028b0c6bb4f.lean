-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__bT_le__2028b0c6bb4f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:43.786072+00:00
-- url     : https://prove2.me/submissions/b186b12f-3f77-4328-866d-1851dedcb450

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c
import Theorems.hex_f5.hex_a1.Thm_P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.BasicNotions.ParameterChoice'
theorem _root_.solution (P : ParameterChoice' D L) (t : D.host.TT) : (L.bT t : ℝ) ≤ 5 / 4 * L.sc.b' := by
  have hk : (0 : ℝ) < D.R.k := by linarith [P.five_le_k]
  have hx := L.sc.one_lt_alt
  have hlog : 0 < Real.log L.sc.x := Real.log_pos hx
  have h2 : 0 ≤ P.Crho * Real.log L.sc.x * L.LaG / D.R.k :=
    div_nonneg (mul_nonneg (mul_nonneg P.Crho_pos.le hlog.le) P.LaG_pos.le) hk.le
  have h3 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
  have h4 := P.rho_le
  unfold LevelStarExponents.rhoP at h4
  have h5 : LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k ≤ 1 / 4 := by
    have : 4 * LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k =
      4 * (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
    linarith
  have h6 : LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
      (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
  have h7 := P.bT_le t
  rw [h6] at h7
  nlinarith [L.sc.b'_pos]
end Formalism.BasicNotions.ParameterChoice'
