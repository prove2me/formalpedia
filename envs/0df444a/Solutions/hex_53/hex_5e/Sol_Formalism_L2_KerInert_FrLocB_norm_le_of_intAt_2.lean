-- Prove2me | solution 2 for Formalism.L2.KerInert.FrLocB.norm_le_of_intAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:16.111573+00:00
-- url     : https://prove2.me/submissions/6b1189ef-aac4-4ff0-8956-c41f219206e7

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
import Theorems.hex_a0.hex_36.Thm_Formalism_L2_KerInert_FrLocB_norm_le_one_of_int
import Theorems.hex_01.hex_d2.Thm_Formalism_L2_KerInert_FrLocB_norm_nat_coprime
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution [Fact p.Prime] (ψ : K →+* ℂ_[p]) {x : K} (h : IntAt p x) : ‖ψ x‖ ≤ 1 := by
  obtain ⟨s, hs, hx⟩ := h
  have h1 : ‖ψ ((s : K) * x)‖ ≤ 1 := by
    letI : Algebra ℤ ℂ_[p] := Ring.toIntAlgebra _
    exact norm_le_one_of_int (isInt_cast (hx.map ψ.toIntAlgHom))
  rwa [map_mul, map_natCast, norm_mul, norm_nat_coprime p hs, one_mul] at h1
end Formalism.L2.KerInert.FrLocB
