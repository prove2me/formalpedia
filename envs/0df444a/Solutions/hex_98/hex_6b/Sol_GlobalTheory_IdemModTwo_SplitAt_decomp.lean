-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.SplitAt.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:04:55.678818+00:00
-- url     : https://prove2.me/submissions/3ca047a4-e650-45fb-b7a7-8ed9e861e721

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_93.hex_56.Thm_GlobalTheory_IdemModTwo_split_alg
import Theorems.hex_07.hex_c8.Thm_GlobalTheory_IdemModTwo_cA_invol
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_ed.hex_fb.Thm_GlobalTheory_IdemModTwo_SplitAt_pl_mul
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_72.hex_eb.Thm_GlobalTheory_IdemModTwo_SplitAt_scalar_inj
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
theorem _root_.solution {v} {e : Formalism.L2.Theta.AE D} (he : SplitAt D v e) (z : Formalism.L2.Theta.AE D)
    (hz : pl D v * (z + cA D z) = pl D v) (β : Af D.host.F) (hβ : e * (z * cA D z) = fj D β * e) :
    ∃ a : Fv D.host.F v, a - a * a = evalV D.host.F v β ∧
      pl D v * z = fj D (singleV D.host.F v a) * e + fj D (singleV D.host.F v (1 - a)) * cA D e := by
  obtain ⟨a, ha⟩ := he.exists_scalar z
  obtain ⟨h1, h2⟩ := split_alg (cA D) (cA_invol D) e z _ he.1 he.2.1 (cA_fj D _) ha (by rw [he.2.2, hz])
  refine ⟨a, ?_, ?_⟩
  · rw [hβ, ← map_mul, ← map_sub] at h2
    rw [he.scalar_inj h2, map_sub, map_mul, evalV_singleV_same]
  · rw [← he.2.2, h1, singleV_sub, map_sub, sub_mul, sub_mul, he.conj.pl_mul, one_mul]
end SplitAt
end GlobalTheory.IdemModTwo
