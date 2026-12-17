-- Prove2me | solution 1 for GlobalTheory.ArLieBase.MaxMinor.mul_mul_eq_smul_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:42:56.899007+00:00
-- url     : https://prove2.me/submissions/61cff741-a74c-430e-910d-0f302c7724bd

import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArLieBase GlobalTheory.ArLieBase.MaxMinor
open Matrix Polynomial
namespace GlobalTheory.ArLieBase.MaxMinor
theorem _root_.solution : ∀ (K : Type) [Field K] (g r : ℕ) (D N : K) (P : Matrix (Fin g) (Fin g) K)
    (U : Matrix (Fin g) (Fin r) K) (Z : Matrix (Fin r) (Fin g) K), D ≠ 0 → N ≠ 0 → P * P = D • P → P.rank = r →
    P * U = D • U → Z * U = N • (1 : Matrix (Fin r) (Fin r) K) → U * Z * P = N • P := by
  intro K _ g r D N P U Z hD hN hP hr hPU hZU
  have hle : LinearMap.range U.mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    refine ⟨D⁻¹ • (U *ᵥ y), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPU,
      Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hD, one_smul]
  have hrU : U.rank = r := by
    apply le_antisymm (Matrix.rank_le_width U)
    have h1 := Matrix.rank_mul_le_right Z U
    have hu : IsUnit (N • (1 : Matrix (Fin r) (Fin r) K)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (pow_ne_zero _ hN).isUnit
    rw [hZU, Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h1
    exact h1
  have heq : LinearMap.range U.mulVecLin = LinearMap.range P.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      show U.rank = P.rank
      rw [hrU, hr])
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  obtain ⟨y, hy⟩ : P *ᵥ v ∈ LinearMap.range U.mulVecLin := heq ▸ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply] at hy
  rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc U Z U, hZU, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mulVec, Matrix.smul_mulVec, hy]
end GlobalTheory.ArLieBase.MaxMinor
