-- Prove2me | solution 1 for GlobalTheory.Models.ModTh.laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T18:02:11.807305+00:00
-- url     : https://prove2.me/submissions/369cafb2-f4ce-43b4-9a72-870120d3e1b5

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.AdmLoc
open ReciprocityTheory.Def (Z1)
variable {k G : Type} [Field k] [Group G]
variable {l n : ℕ} {R : RingPG k l}
namespace GlobalTheory.Models
namespace ModTh
theorem _root_.solution {F : DFun R n G} {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) : Law.All F Dt M.data :=
  ⟨M.ω_ne, M.base_obj, M.base_abc, M.base_sen, M.base_sum, M.base_e, ⟨M.T_m, M.std_model, M.std_sen⟩,
    fun e h h' => ⟨M.χ_obj e h h', M.χ_lat e h h'⟩, M.χ_model, M.χ_zero⟩
end ModTh
end GlobalTheory.Models
