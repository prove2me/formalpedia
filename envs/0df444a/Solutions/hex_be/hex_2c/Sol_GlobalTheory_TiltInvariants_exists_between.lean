-- Prove2me | solution 1 for GlobalTheory.TiltInvariants.exists_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:45.334225+00:00
-- url     : https://prove2.me/submissions/397cdfc1-5af9-480f-b022-cf975d0bd92d

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_87.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMemCyclotomicLayerPrimeRpow
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_6e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTateMaximalIdealKillsFirstCohomologyStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_78.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfNormSubLtOne
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_b1.Thm_GlobalTheory_Cyc_exists_primitiveRoot_Om
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_Cyc_norm_primitiveRoot_sub_one
import Theorems.hex_26.hex_85.Thm_GlobalTheory_UnramValue_norm_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TiltInvariants
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TiltInvariants
theorem _root_.solution (K : FinExt l) :
    ∃ a ∈ inC (Kinf K), ‖(l : PadicComplex l)‖ < ‖a‖ ∧ ‖a‖ < 1 := by
  have hp : l.Prime := Fact.out
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hp.two_le
  have hl1 : (1 : ℝ) < l := by linarith
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_Om (l := l) 2
  have h1 := norm_primitiveRoot_sub_one l 2 (by norm_num) (ζ : PadicComplex l)
    (hζ.map_of_injective (f := algebraMap (Om l) (PadicComplex l)) (RingHom.injective _))
  have hmem : ζ ∈ Kinf K :=
    (le_sup_right : _ ≤ Kinf K) (IntermediateField.subset_adjoin _ _ ⟨2, hζ.pow_eq_one⟩)
  have hl : ‖(l : PadicComplex l)‖ = (l : ℝ) ^ (-1 : ℝ) := by
    rw [← map_natCast (algebraMap (Om l) (PadicComplex l)), Real.rpow_neg_one,
      ← GlobalTheory.UnramValue.norm_l]
    exact PadicComplex.norm_extends l _
  have he : (1 : ℝ) < (l : ℝ) ^ (2 - 1) * ((l : ℝ) - 1) := by
    norm_num; nlinarith
  refine ⟨(ζ : PadicComplex l) - 1, ⟨ζ - 1, sub_mem hmem (one_mem _), ?_⟩, ?_, ?_⟩
  · exact (map_sub (algebraMap (Om l) (PadicComplex l)) ζ 1).trans (by rw [map_one]; rfl)
  · rw [h1, hl, Real.rpow_lt_rpow_left_iff hl1, lt_div_iff₀ (by linarith)]
    linarith
  · rw [h1]
    exact Real.rpow_lt_one_of_one_lt_of_neg hl1 (div_neg_of_neg_of_pos (by norm_num) (by linarith))
end GlobalTheory.TiltInvariants
