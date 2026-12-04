-- Prove2me | solution 1 for GlobalTheory.DRFil.ddRSpanAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:03:45.119806+00:00
-- url     : https://prove2.me/submissions/33a23d10-f01d-4ffc-93a4-6b321bf33b21

import Mathlib
import Definitions.hex_bc.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DualExactSequence
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedPowOfUnits
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndepOfLinearIndependentDdRE
import Definitions.hex_b8.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulLeFinrankDdROfSpans
import Definitions.hex_0f.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinBasisSubsetOfIsField
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanDOfFixed
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_e9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLeStatement
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorBcrisToBdR
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_DRFil_crys
import Theorems.hex_9b.hex_51.Thm_GlobalTheory_DRFil_mulR_mem_DdR
import Theorems.hex_a0.hex_79.Thm_P2M_GlobalTheory_DRFil__V_mem_DdR_4a0c80958f6e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRFil
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)
include T
open GlobalTheory.IndefiniteRowSideFullHecke.DualExactSequence
variable (K LL : FinExt l)
namespace GlobalTheory.DRFil
theorem _root_.solution : DdRSpanAt P K LL := by
  intro L h
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨m, c, x, hx, rfl⟩ := (crys T K LL L.ρ h).2 y hy
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨c i, x i, hx i, rfl⟩
  · rintro _ ⟨c, x, hx, rfl⟩
    exact mulR_mem_DdR (P.PD K) L.ρ c (ιV_mem_DdR (P.PD K) L.ρ hx)
end GlobalTheory.DRFil
