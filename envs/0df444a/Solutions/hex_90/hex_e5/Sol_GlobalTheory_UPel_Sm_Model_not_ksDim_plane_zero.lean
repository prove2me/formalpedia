-- Prove2me | solution 1 for GlobalTheory.UPel.Sm.Model.not_ksDim_plane_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:00:51.725402+00:00
-- url     : https://prove2.me/submissions/d5fd903e-4d5a-4e92-a38a-93b3e4aa3826

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMap
import Definitions.hex_da.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompAlt
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Theorems.hex_4f.hex_f4.Thm_GlobalTheory_UPel_Sm_Model_KSDim_unique
import Theorems.hex_fd.hex_84.Thm_GlobalTheory_UPel_Sm_Model_ksDim_plane
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable (k : Type) [Field k]
namespace GlobalTheory.UPel.Sm.Model
theorem _root_.solution : ¬ KSDim (Int.castRingHom (Module.End k (k × k))) (ω₂ k) (L₁ k) ⊥ 0 :=
  fun h => absurd (KSDim.unique h (ksDim_plane k)) (by norm_num)
end GlobalTheory.UPel.Sm.Model
