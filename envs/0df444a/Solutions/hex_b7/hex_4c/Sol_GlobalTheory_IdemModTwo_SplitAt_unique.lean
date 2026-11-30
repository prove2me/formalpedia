-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.SplitAt.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:17:23.429529+00:00
-- url     : https://prove2.me/submissions/ab197b15-a7cb-449f-b6da-ea7cac58434b

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_07.hex_c8.Thm_GlobalTheory_IdemModTwo_cA_invol
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_ed.hex_fb.Thm_GlobalTheory_IdemModTwo_SplitAt_pl_mul
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp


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
theorem _root_.solution {v} {e e' : Formalism.L2.Theta.AE D} (he : SplitAt D v e) (he' : SplitAt D v e') :
    e' = e ∨ cA D e' = e := by
  obtain ⟨a, ha, h⟩ := he.decomp e' (by rw [mul_add, he'.pl_mul, he'.conj.pl_mul, he'.2.2]) 0
    (by rw [he'.2.1, map_zero, mul_zero, zero_mul])
  have h0 : singleV D.host.F v 0 = 0 := by
    rw [← sub_self (0 : Fv D.host.F v), singleV_sub, sub_self]
  rw [map_zero, ← mul_one_sub, mul_eq_zero, sub_eq_zero] at ha
  rw [he'.pl_mul] at h
  rcases ha with rfl | rfl
  · right
    rw [h0, map_zero, zero_mul, zero_add, sub_zero, he.conj.pl_mul] at h
    rw [h, cA_invol]
  · left
    rwa [sub_self, h0, map_zero, zero_mul, add_zero, he.pl_mul] at h
end SplitAt
end GlobalTheory.IdemModTwo
