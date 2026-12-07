-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.isCompact_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:17:16.472513+00:00
-- url     : https://prove2.me/submissions/a5b3cbef-2cbf-45cc-8f76-0cfdb0704833

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.IndicatorFunctionIdentity
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (InDual)
open scoped Pointwise Topology
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace GlobalTheory.FinPl.Comm
theorem _root_.solution (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k] : IsCompact (L : Set (n → k)) := by
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (inferInstance : L.IsLattice k).fg
  have hset : (L : Set (n → k)) = Set.range fun c : Fin m → 𝒪[k] => ∑ i, c i • v i := by
    ext x
    rw [SetLike.mem_coe, ← hv, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
  rw [hset]
  refine isCompact_range (continuous_finset_sum _ fun i _ => continuous_pi fun j => ?_)
  change Continuous fun c : Fin m → 𝒪[k] => (c i : k) * v i j
  exact (continuous_subtype_val.comp (continuous_apply i)).mul continuous_const
end GlobalTheory.FinPl.Comm
