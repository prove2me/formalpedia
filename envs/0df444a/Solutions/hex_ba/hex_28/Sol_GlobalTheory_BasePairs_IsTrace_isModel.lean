-- Prove2me | solution 1 for GlobalTheory.BasePairs.IsTrace.isModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:55:32.670609+00:00
-- url     : https://prove2.me/submissions/33a514e8-c4f5-45d1-8b8f-496226ee0fe1

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l}
namespace GlobalTheory.BasePairs
namespace IsTrace
theorem _root_.solution {F : DFun R n G} {Base : ∀ A : Ob k G, Lats k n A.m → Prop} {A C : Ob k G}
    (hC : F.Obj C) {N : Lats k n A.m} {L : Lats k n C.m} (h : IsTrace F A N C L) (hb : Base C L) :
    IsModel F Base A N := by
  obtain ⟨a, ha, hi, rfl⟩ := h
  refine ⟨C, L, A, a, LinearMap.id, hb, ha, hi, fun _ _ => rfl, Function.surjective_id, ?_⟩
  funext i
  change _ = Submodule.map _ _
  rw [F.map_id A (F.obj_sub A C a ha hi hC)]
  exact (Submodule.map_id _).symm
end IsTrace
end GlobalTheory.BasePairs
