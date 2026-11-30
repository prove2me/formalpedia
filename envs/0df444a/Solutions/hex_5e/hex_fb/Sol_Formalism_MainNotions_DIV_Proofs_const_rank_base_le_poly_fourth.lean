-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.const_rank_base_le_poly_fourth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:30.016982+00:00
-- url     : https://prove2.me/submissions/b9f568bd-b859-4142-b293-d94b32ee2d96

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
namespace _root_.Formalism.MainNotions.DIV.Proofs
theorem _root_.solution (C : ℝ) : C * D.R.m * L.B0 ≤ |C| * szPol L ^ 4 * L.sc.b := by
  have hB : L.B0 = (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L := rfl
  have hP := one_le_szPol L
  have hb := one_le_b L
  have hL0 := (sc_L_pos L).le
  have q : (D.R.m : ℝ) * ((D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L) ≤ szPol L * (szPol L * szPol L * L.sc.b * szPol L) := by
    have := f_le L; have := m_le L; have := L_le L
    gcongr
  have q0 : 0 ≤ (D.R.m : ℝ) * ((D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L) := by positivity
  rw [hB]
  calc C * D.R.m * ((D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L)
      = C * ((D.R.m : ℝ) * ((D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L)) := by ring
    _ ≤ |C| * ((D.R.m : ℝ) * ((D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L)) := mul_le_mul_of_nonneg_right (le_abs_self _) q0
    _ ≤ |C| * (szPol L * (szPol L * szPol L * L.sc.b * szPol L)) := mul_le_mul_of_nonneg_left q (abs_nonneg _)
    _ = |C| * szPol L ^ 4 * L.sc.b := by ring
end _root_.Formalism.MainNotions.DIV.Proofs
end Formalism.MainNotions.DIV.Proofs.HHParts
