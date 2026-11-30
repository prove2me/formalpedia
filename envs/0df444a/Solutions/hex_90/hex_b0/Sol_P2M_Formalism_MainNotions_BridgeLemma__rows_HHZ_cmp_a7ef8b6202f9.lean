-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:25:01.607717+00:00
-- url     : https://prove2.me/submissions/bb76b7e4-58cf-4f5a-b998-0c480940e4c4

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_a3.hex_f7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_cmp_c51a68af6552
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) {b : ℝ} (hb : 1 ≤ b) (c Ch : ℝ) (Z : GramM D) :
    HHZ D b c Z ≤ b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f +
      4 * (max (Ch - c) 0 * (D.R.m : ℝ) ^ 2 * D.R.f * ((D.R.rS : ℝ) + 1))) * sizeZ D b Ch Z ^ 4 := by
  have hb0 : 0 < b := by linarith
  have h1 := rows_sizeZ_cmp hrd hb c Ch Z
  have h0 : 0 ≤ sizeZ D b c Z := le_trans zero_le_one (rows_one_le_sizeZ b c Z)
  have hpos : 0 ≤ b ^ (c * (D.R.m : ℝ) ^ 2 * D.R.f) := (Real.rpow_pos_of_pos hb0 _).le
  unfold HHZ
  set E := max (Ch - c) 0 * (D.R.m : ℝ) ^ 2 * D.R.f * ((D.R.rS : ℝ) + 1) with hE
  have h4 : sizeZ D b c Z ^ 4 ≤ (b ^ E * sizeZ D b Ch Z) ^ 4 := by
    first
      | exact pow_le_pow_left h0 h1 4
      | exact pow_le_pow_left₀ h0 h1 4
  have e1 : (b ^ (c * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (c * (D.R.m : ℝ)) =
      b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) := by
    rw [← Real.rpow_mul hb0.le]
    congr 1
    ring
  have e2 : (b ^ E) ^ 4 = b ^ (4 * E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1
    push_cast
    ring
  calc (b ^ (c * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (c * (D.R.m : ℝ)) * sizeZ D b c Z ^ 4
      ≤ (b ^ (c * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (c * (D.R.m : ℝ)) * (b ^ E * sizeZ D b Ch Z) ^ 4 :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hpos _)
    _ = b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f + 4 * E) * sizeZ D b Ch Z ^ 4 := by
        rw [e1, mul_pow, e2, Real.rpow_add hb0]
        ring
end Formalism.MainNotions.BridgeLemma₂
