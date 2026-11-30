-- Prove2me | solution 1 for GlobalTheory.WachTie.eq_neg_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:42.820341+00:00
-- url     : https://prove2.me/submissions/552a7d23-a72b-4a6a-914c-3667629da9ee

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueAlgHomOfPadicLocalization
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_85.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordInjectiveRangeMem
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixGamma
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_2e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearMatrixComm
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Theorems.hex_50.hex_87.Thm_GlobalTheory_CycFr_prime_X_sub_C
import Theorems.hex_49.hex_2d.Thm_GlobalTheory_CycFr_sub_one_mem_max


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr
open GlobalTheory GlobalTheory.WachTie
namespace GlobalTheory.WachTie
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hu : ¬ IsUnit (l : O)) (ξ : O⟦X⟧) (x ζ : O)
    (hζ : IsPrimitiveRoot ζ l) (hd : X - C (ζ - 1) ∣ ξ - C x) (hq : lvl l O 0 ∣ ξ + (l : O⟦X⟧)) :
    x = -(l : O) := by
  have h4 : X - C (ζ - 1) ∣ lvl l O 0 := by
    have h5 : lvl l O 0 = ∑ i ∈ Finset.range l, ((1 + X) ^ i - C ζ ^ i) := by
      rw [Finset.sum_sub_distrib]
      simp only [← map_pow]
      rw [← map_sum, hζ.geom_sum_eq_zero (Fact.out : l.Prime).one_lt]
      simp [lvl]
    rw [h5]
    refine Finset.dvd_sum fun i _ => ?_
    convert sub_dvd_pow_sub_pow (1 + X) (C ζ) i using 1
    rw [map_sub, map_one]; ring
  have h6 := (prime_X_sub_C _ (sub_one_mem_max hu ζ hζ.pow_eq_one)).2 (x + l) (by
    convert (h4.trans hq).sub hd using 1
    rw [map_add, map_natCast]; ring)
  exact eq_neg_of_add_eq_zero_left h6
end GlobalTheory.WachTie
