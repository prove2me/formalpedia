-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Sc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:11.99913+00:00
-- url     : https://prove2.me/submissions/0a5f66b3-9e04-4d5e-b13a-5175e8745778

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : L.Sc ≤ L.sc.b' / L.sc.x := by

  have hS' := hS
  unfold Formalism.MainNotions.SizesAt at hS'
  obtain ⟨-, -, hK, -, -, -, -, -, hLa, -, -, -, -, -, -, -, hDel, -⟩ := hS'
  unfold Formalism.MainNotions.SizeK at hK
  unfold Formalism.MainNotions.SizeLa at hLa
  unfold Formalism.MainNotions.SizeDel at hDel
  unfold Formalism.MainNotions.szTh at hK hLa
  obtain ⟨-, -, -, -, -, hSc, -⟩ := hDel
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have heps : 0 < L.sc.eps := L.sc.eps_pos
  have hb : 0 < L.sc.b' := Formalism.BasicNotions.Scale.b'_pos (s := L.sc)
  have hk0 : (0:ℝ) < D.R.k := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hK.1
  have key : L.LaG * L.sc.x ≤ D.R.k := by
    calc L.LaG * L.sc.x ≤ L.sc.x ^ (L.sc.eps + L.sc.eps / 100) * L.sc.x :=
          mul_le_mul_of_nonneg_right hLa.2 hx0.le
      _ = L.sc.x ^ (L.sc.eps + L.sc.eps / 100 + 1) := by
          rw [Real.rpow_add hx0 (L.sc.eps + L.sc.eps / 100) 1, Real.rpow_one]
      _ ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - L.sc.eps / 100) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      _ ≤ D.R.k := hK.1
  have h1 : L.LaG * L.sc.b' / D.R.k = (L.LaG * L.sc.x) * (L.sc.b' / L.sc.x) / D.R.k := by
    field_simp
  have h2 : L.LaG * L.sc.b' / D.R.k ≤ L.sc.b' / L.sc.x := by
    rw [h1, div_le_iff₀ hk0, mul_comm (L.sc.b' / L.sc.x)]
    exact mul_le_mul_of_nonneg_right key (div_pos hb hx0).le
  have h3 : 0 < L.sc.b' / L.sc.x := div_pos hb hx0
  linarith
end Formalism.MainNotions.G.Joints
