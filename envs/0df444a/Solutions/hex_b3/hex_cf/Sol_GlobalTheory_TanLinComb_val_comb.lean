-- Prove2me | solution 1 for GlobalTheory.TanLinComb.val_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:29.448615+00:00
-- url     : https://prove2.me/submissions/4e0ca5e0-1a88-4aad-8d37-5bd156e3943d

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieBasisOfHolUnif
import Definitions.hex_31.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieComb
import Theorems.hex_b9.hex_03.Thm_P2M_GlobalTheory_TanLinComb_specMap_comp__b7f088dfd7bd
import Theorems.hex_d1.hex_ee.Thm_GlobalTheory_TanLinComb_homF_mapP
import Theorems.hex_05.hex_0b.Thm_GlobalTheory_TanLinComb_homF_L
import Theorems.hex_81.hex_92.Thm_GlobalTheory_TanLinComb_mapP_L
import Theorems.hex_86.hex_b8.Thm_GlobalTheory_TanLinComb_valR_spMap_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3c.hex_7c.Thm_GlobalTheory_UnifLieBasis_spMap_jetAug_surjective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8f.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_comp_qD
import Theorems.hex_5d.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_restrictDiag_comp_incl_fst
import Theorems.hex_06.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_restrictDiag_comp_incl_snd
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.TanLinComb
variable {R : Type} [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ]
variable {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.TanLinComb
theorem _root_.solution {x y : TP R (DualNumber ℂ) ⟶ G} (hx : IsT x) (hy : IsT y) (U : (TF (R := R) ℂ ⊗ G).left.Opens)
    (f : Γ((TF (R := R) ℂ ⊗ G).left, U)) (h0 : ⊤ ≤ x0 G ⁻¹ᵁ U) :
    ∃ t : TrivSqZeroExt ℂ (ℂ × ℂ), ∀ l : ℂ × ℂ →ₗ[ℂ] ℂ,
      valR (L ((mapP (Chart.scaleD (l ((1 : ℂ), (0 : ℂ)))) ≫ x) * (mapP (Chart.scaleD (l ((0 : ℂ), (1 : ℂ)))) ≫ y))).left U f =
        TrivSqZeroExt.map l t := by
  let P : TP R (Chart.JetR ℂ (Fin 2) 1) ⟶ G := (mapP (Chart.qD 0) ≫ x) * (mapP (Chart.qD 1) ≫ y)
  have hP : homF (Chart.jetAug ℂ (Fin 2) 1) ≫ P = 1 := by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, homF_mapP, homF_mapP, Chart.jetAug_comp_qD,
      Chart.jetAug_comp_qD]
    unfold IsT at hx hy
    rw [hx, hy, _root_.mul_one]
  have hred : spMap (Chart.jetAug ℂ (Fin 2) 1).toRingHom ≫ (L P).left = x0 G := by
    have := congrArg CommaMorphism.left (homF_L (Chart.jetAug ℂ (Fin 2) 1) P)
    rw [hP] at this
    exact this
  have hPU : ⊤ ≤ (L P).left ⁻¹ᵁ U := fun p _ => by
    obtain ⟨q, rfl⟩ := UnifLieBasis.spMap_jetAug_surjective p
    rw [← hred] at h0
    exact h0 (Set.mem_univ q)
  refine ⟨Chart.deltaJ (TangentOrigin.evalPt (L P).left U hPU f), fun l => ?_⟩
  have hval : mapP (Chart.rD l) ≫ P =
      (mapP (Chart.scaleD (l ((1 : ℂ), (0 : ℂ)))) ≫ x) * (mapP (Chart.scaleD (l ((0 : ℂ), (1 : ℂ)))) ≫ y) := by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, specMap_comp₃, specMap_comp₃, Chart.restrictDiag_comp_incl_fst, Chart.restrictDiag_comp_incl_snd]
  rw [← hval, ← mapP_L]
  exact valR_spMap_comp (Chart.rD l).toRingHom (L P).left U hPU f
end GlobalTheory.TanLinComb
