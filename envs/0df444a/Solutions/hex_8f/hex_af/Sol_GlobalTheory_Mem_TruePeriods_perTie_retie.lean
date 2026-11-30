-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.perTie_retie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:40:02.419141+00:00
-- url     : https://prove2.me/submissions/fa120fa5-8f38-4b5d-896f-b9822dcb385a

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_16.hex_25.Thm_GlobalTheory_Mem_TruePeriods_isCurveIdeal_ccK
import Theorems.hex_0f.hex_d7.Thm_GlobalTheory_Mem_TruePeriods_data_of_fieldOK
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_Mem_TruePeriods_span_gen
import Theorems.hex_8f.hex_bd.Thm_GlobalTheory_Mem_TruePeriods_om_eq
import Theorems.hex_bb.hex_97.Thm_GlobalTheory_Mem_TruePeriods_thOne_sq
import Theorems.hex_74.hex_2a.Thm_GlobalTheory_Glob_ExtraTie_om_eq
import Theorems.hex_22.hex_f6.Thm_GlobalTheory_Mem_Per_Model_om_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}
namespace GlobalTheory.Mem.TruePeriods
theorem _root_.solution (hF : FieldOK D.host D.what₂.embLL D.embE) (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ)
    (h2 : g2 (lamOf D D.host.ccK δ) ∈ coefM D) (h3 : g3 (lamOf D D.host.ccK δ) ∈ coefM D) :
    PerTie (retie D) D.host.ccK δ := by
  have hL : ∀ x, D.what₂.embLL x ∈ coefM D := fun x => ⟨x, rfl⟩
  have hM : DataIn D (tor0 D D.host.ccK δ) (coefM D) := ⟨(data_of_fieldOK hF h hL).1, h2, h3⟩
  have hs : ∀ (s : D.what₂.LL →+* ℂ) x, s x = rhoOf D.what₂.embLL s (into D (coefM D) hL x) := fun s x =>
    (rhoOf_imEquiv D.what₂.embLL s x).symm
  exact ⟨⟨isCurveIdeal_ccK D, h⟩, hM,
    fun τ => ⟨_, span_gen hF hL τ, fun s => om_eq hF h hL hM _ s (hs s) τ⟩,
    fun s t ht => thOne_sq hF h hL hM _ s (hs s) t ht⟩
end GlobalTheory.Mem.TruePeriods
