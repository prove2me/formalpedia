-- Prove2me | solution 1 for GlobalTheory.ConjMark.det_sub_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:22.182593+00:00
-- url     : https://prove2.me/submissions/3dc76c0e-a2a5-4772-86e7-0f272405def9

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_ea.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingConj
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsSplitPeriod
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_f2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitaryStatement
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletionStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvarianceStatement
import Definitions.hex_27.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompatStatement
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryMatrixOfLatticeIsometry
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThird
import Definitions.hex_61.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqSmulOfFinrankOne
import Definitions.hex_9f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingConjugateComponentAdelic
import Theorems.hex_1c.hex_b7.Thm_GlobalTheory_ConjMark_prod_sub_prod_mem
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_bd.hex_cf.Thm_GlobalTheory_AdLat_one_tmul_mem_adelicCompletionOfElementSet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory.CompRat
open GlobalTheory GlobalTheory.ConjMark
open GlobalTheory.AdLat
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ConjMark
theorem _root_.solution {n : ℕ} (I : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≤ 1)
    (cI : Fin n → FractionalIdeal (𝓞 E)⁰ E) (hc : ∀ a, cI a ≠ 0) (k : Matrix (Fin n) (Fin n) (RA F E))
    (h : ∀ i j, (k - 1) i j ∈ hat1 F ((I * (cI i * (cI j)⁻¹) : FractionalIdeal (𝓞 E)⁰ E) : Set E)) :
    k.det - 1 ∈ hat1 F (I : Set E) := by
  rw [← Matrix.det_one (n := Fin n) (R := RA F E), Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine sum_mem fun σ _ => ?_
  have := prod_sub_prod_mem F Finset.univ I hI (fun j => cI (σ j) * (cI j)⁻¹) (fun j => k (σ j) j)
    (fun j => (1 : Matrix (Fin n) (Fin n) (RA F E)) (σ j) j) (fun j => by
      by_cases hj : σ j = j
      · rw [hj, Matrix.one_apply_eq, mul_inv_cancel₀ (hc j), Algebra.TensorProduct.one_def]
        exact one_tmul_mem_adelicCompletionOfElementSet F (FractionalIdeal.one_mem_one _)
      · rw [Matrix.one_apply_ne hj]
        exact zero_mem _) (fun j => h _ _)
  rw [Finset.prod_mul_distrib, Equiv.prod_comp σ cI, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hc i), mul_one] at this
  rw [← smul_sub, Units.smul_def]
  exact zsmul_mem this _
end GlobalTheory.ConjMark
