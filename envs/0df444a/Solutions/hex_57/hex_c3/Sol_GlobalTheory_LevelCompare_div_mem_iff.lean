-- Prove2me | solution 1 for GlobalTheory.LevelCompare.div_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:20:29.847502+00:00
-- url     : https://prove2.me/submissions/bd0df3c2-7146-4e79-8f6b-fa5a731c2420

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_7b.hex_63.Thm_GlobalTheory_LevelCompare_serMul_mul
import Theorems.hex_d9.hex_18.Thm_GlobalTheory_LevelCompare_serMul_X_pow
import Theorems.hex_c2.hex_7c.Thm_GlobalTheory_LevelCompare_serMul_mem_shiftSer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {L M M' M'' : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
namespace GlobalTheory.LevelCompare
theorem _root_.solution {w : L⟦X⟧} (hw : IsUnit w) (k : ℕ) {u : ℤ → M} (hu : IsLaurent u) (D : Submodule L M) :
    u ∈ shiftSer 0 D ↔ serMul ((X * w) ^ k) u ∈ shiftSer (-(k : ℤ)) D := by
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  constructor
  · intro h
    have h1 := serMul_mem_shiftSer (w ^ k) h
    rw [mul_pow, serMul_mul _ _ hu]
    exact ⟨fun j hj => by rw [serMul_X_pow]; exact h1.1 _ (by omega), fun j => by rw [serMul_X_pow]; exact h1.2 _⟩
  · intro h
    have h1 := serMul_mem_shiftSer (w' ^ k) h
    rw [← serMul_mul _ _ hu, ← mul_pow, mul_left_comm, mul_comm w', hw', mul_one] at h1
    refine ⟨fun j hj => ?_, fun j => ?_⟩
    · have := h1.1 (j + k) (by omega)
      rwa [serMul_X_pow, add_sub_cancel_right] at this
    · have := h1.2 (j + k)
      rwa [serMul_X_pow, add_sub_cancel_right] at this
end GlobalTheory.LevelCompare
