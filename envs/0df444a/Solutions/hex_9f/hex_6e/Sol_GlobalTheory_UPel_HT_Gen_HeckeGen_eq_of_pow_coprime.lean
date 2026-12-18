-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.HeckeGen.eq_of_pow_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:35:10.836985+00:00
-- url     : https://prove2.me/submissions/f85c75d3-4d9e-42ae-87ae-eb73e679ddda

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_86.hex_35.Thm_GlobalTheory_UPel_HT_Gen_HeckeGen_crt_pow_pow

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
theorem _root_.solution {q a : ℕ} (h : q.Coprime a) {t t' : M} (h₁ : t ^ q = t' ^ q) (h₂ : t ^ a = t' ^ a) :
    t = t' := by
  rw [← crt_pow_pow h t, h₁, h₂, crt_pow_pow h]
end GlobalTheory.UPel.HT.Gen.HeckeGen
