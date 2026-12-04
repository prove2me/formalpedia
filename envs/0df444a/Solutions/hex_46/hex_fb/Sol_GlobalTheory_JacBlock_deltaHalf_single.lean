-- Prove2me | solution 1 for GlobalTheory.JacBlock.deltaHalf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:18:55.307901+00:00
-- url     : https://prove2.me/submissions/ff04cfc0-0ab2-4418-8f31-199a4bc79ade

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_DoubleCosetSetoidRelIffMem
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameBlockVectorJacquetNonzero
import Theorems.hex_da.hex_26.Thm_GlobalTheory_JacBlock_single_mem_KO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.JacBlock
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.JacBlock
theorem _root_.solution {r t : ℕ} (j : Fin t) {g : GL (Fin (sizes r t j.succ)) k}
    (hg : g ∈ KO k (Fin (sizes r t j.succ))) : deltaHalf k (fun a => Fin (sizes r t a)) (single j g) = 1 := by
  rw [deltaHalf_apply]
  refine Finset.prod_eq_one fun a _ => isUnram_absPow k _ _ ?_
  exact GlobalTheory.StepData.valuation_det_of_mem_KO (single_mem_KO j hg a)
end GlobalTheory.JacBlock
