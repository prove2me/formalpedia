-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.SplitAt.exists_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:02:22.732885+00:00
-- url     : https://prove2.me/submissions/50f3516a-887a-4a1f-be75-9a0338c14588

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_c8.hex_5a.Thm_GlobalTheory_IdemModTwo_exists_add_cA
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_19.hex_f5.Thm_GlobalTheory_IdemModTwo_algebraMap_mul_fj
import Theorems.hex_ed.hex_fb.Thm_GlobalTheory_IdemModTwo_SplitAt_pl_mul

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
theorem _root_.solution {v} {e : Formalism.L2.Theta.AE D} (he : SplitAt D v e) (z : Formalism.L2.Theta.AE D) :
    ∃ a : Fv D.host.F v, e * z = fj D (singleV D.host.F v a) * e := by
  obtain ⟨y, hy⟩ := exists_add_cA D (e * z)
  refine ⟨evalV D.host.F v y.2 * 1, ?_⟩
  rw [← singleV_mul, ← algebraMap_mul_fj, mul_assoc, he.pl_mul, ← hy, map_mul]
  linear_combination (-z) * he.1 - cA D z * he.2.1
end SplitAt
end GlobalTheory.IdemModTwo
