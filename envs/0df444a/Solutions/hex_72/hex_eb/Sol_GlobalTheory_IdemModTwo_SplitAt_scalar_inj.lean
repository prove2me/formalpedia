-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.SplitAt.scalar_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:28:13.728935+00:00
-- url     : https://prove2.me/submissions/96b454f9-8fee-4e47-853d-ed8bafaf4d9f

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_16.hex_d9.Thm_GlobalTheory_IdemModTwo_fj_inj
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
namespace GlobalTheory.IdemModTwo
namespace SplitAt
theorem _root_.solution {v} {e : Formalism.L2.Theta.AE D} (he : SplitAt D v e) {α β : Af D.host.F}
    (h : fj D α * e = fj D β * e) : evalV D.host.F v α = evalV D.host.F v β := by
  have h' := congrArg (cA D) h
  rw [map_mul, map_mul, cA_fj, cA_fj] at h'
  have h2 : fj D α * pl D v = fj D β * pl D v := by
    rw [← he.2.2, mul_add, mul_add, h, h']
  rw [← map_mul, ← map_mul] at h2
  have h3 := congrArg (evalV D.host.F v) (fj_inj D h2)
  rwa [map_mul, map_mul, evalV_singleV_same, mul_one, mul_one] at h3
end SplitAt
end GlobalTheory.IdemModTwo
