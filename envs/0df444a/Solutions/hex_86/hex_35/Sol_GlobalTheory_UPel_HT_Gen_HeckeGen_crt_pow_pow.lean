-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.HeckeGen.crt_pow_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:32:09.078939+00:00
-- url     : https://prove2.me/submissions/2313607d-bdc7-41ec-9294-61a6ba3939b5

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_1c.hex_c9.Thm_GlobalTheory_UPel_HT_Gen_HeckeGen_bezout
import Theorems.hex_ce.hex_a3.Thm_GlobalTheory_TateGlue_bezout


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeGen
variable {M : Type} [CommGroup M]
namespace GlobalTheory.UPel.HT.Gen.HeckeGen
theorem _root_.solution {q a : ℕ} (h : q.Coprime a) (t : M) : crt q a (t ^ q) (t ^ a) = t := by
  rw [crt, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, bezout h, zpow_one]
end GlobalTheory.UPel.HT.Gen.HeckeGen
