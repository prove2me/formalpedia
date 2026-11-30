-- Prove2me | solution 1 for GlobalTheory.TateGlue.glue_pow_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:08.437674+00:00
-- url     : https://prove2.me/submissions/887048d6-7ebf-4180-a091-28e4e924bb00

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
import Theorems.hex_10.hex_e8.Thm_GlobalTheory_TateGlue_zpow_left
import Theorems.hex_16.hex_09.Thm_GlobalTheory_TateGlue_zpow_pow_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {G : Type} [CommGroup G] {N P : ℕ} (h : N.Coprime P) {a b : G} (ha : a ^ P = 1)
    (hb : b ^ N = 1) : glue N P a b ^ N = a := by
  rw [glue, mul_pow, zpow_pow_comm b, hb, one_zpow, _root_.mul_one, zpow_pow_comm, ← zpow_natCast, ← zpow_mul,
    zpow_left h ha]
end GlobalTheory.TateGlue
