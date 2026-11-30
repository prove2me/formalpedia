-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_proof_be627bd7a0e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:44:19.514446+00:00
-- url     : https://prove2.me/submissions/953f8c93-e0cc-47f6-8b2b-ca40f7f4cbcc

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
import Theorems.hex_49.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_mem_mCoordIdeal_of_homog_59e961e89873
import Theorems.hex_fb.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_map_piece_3f57fd27a685
import Theorems.hex_30.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_eq_map_afd13c92e2e9
import Theorems.hex_9b.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_map_mulLeft_4e4a252a6629
import Theorems.hex_87.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_pair_075748e3dbfb
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_97.hex_e2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_X__ddfde4c79f12
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_4c.hex_3d.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_mem_mHom_iff_eb27d564b98b5c3f
import Theorems.hex_bd.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sec_eq_span_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open TwoBlockPieceIndex
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockPieceIndex
theorem _root_.solution : TwoBlockPieceIndex.Statement := by
  intro D Ω _ _ κ _ x B c l hX hx hB hsp hl a b
  have hxc : x ⟨(), c⟩ ≠ 0 := hx.ne_zero _
  set x' := matAct B x with hx'
  have hnum : IsMultiHomog (twoBlockNum l) (Pi.single 1 1) := by
    refine (mem_mHom_iff _ _).mp (Submodule.sum_mem _ fun j _ => ?_)
    rw [C_mul']
    exact Submodule.smul_mem _ _ ((mem_mHom_iff _ _).mpr (isMultiHomog_X' (ι := FinTwoTypeFamily κ) 1 j.2))
  have hout := map_piece (pair x x') (isMultiHomog_X' (ι := FinTwoTypeFamily κ) 0 c) 1 ![a, b]
  have hin := map_piece (pair x x') hnum 0 ![a, b]
  have d1 : (![a, b] + (Pi.single 0 1 + Pi.single 1 1) : Fin 2 → ℕ) = ![a + 1, b + 1] := by
    funext k
    fin_cases k <;> simp
  have d2 : (![a, b] + (Pi.single 1 1 + Pi.single 0 1) : Fin 2 → ℕ) = ![a + 1, b + 1] := by
    funext k
    fin_cases k <;> simp
  have gout : aeval (pair x x') (X ⟨0, c⟩ : MRing (FinTwoTypeFamily κ)) = x ⟨(), c⟩ := by simp [pair]
  have gin : aeval (pair x x') (twoBlockNum l) = x ⟨(), c⟩ := by
    rw [hl]
    simp [twoBlockNum, pair, hx']
  rw [d1, gout] at hout
  rw [d2, gin] at hin
  have hY1 : Submodule.span ℤ (Set.range fun j : κ => pair x x' ⟨1, j⟩) = Submodule.span ℤ (Set.range x') := by
    congr 1
    ext v
    simp only [Set.mem_range, pair]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(), i⟩, by simp⟩
    · rintro ⟨⟨⟨⟩, i⟩, rfl⟩
      exact ⟨i, by simp⟩
  have hY0 : Submodule.span ℤ (Set.range fun j : κ => pair x x' ⟨0, j⟩) = Submodule.span ℤ (Set.range x) := by
    congr 1
    ext v
    simp only [Set.mem_range, pair]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(), i⟩, by simp⟩
    · rintro ⟨⟨⟨⟩, i⟩, rfl⟩
      exact ⟨i, by simp⟩
  have hker : ∀ u ∈ mHom (FinTwoTypeFamily κ) ![a + 1, b + 1], (aeval (pair x x')).toLinearMap u = 0 →
      u ∈ (twoBlockMInner x x' l).restrictScalars ℤ ⊓ mHom (FinTwoTypeFamily κ) ![a + 1, b + 1] := fun u hu h0 =>
    ⟨(Submodule.restrictScalars_mem ℤ _ _).mpr
      (Ideal.mem_sup_left (mem_mCoordIdeal_of_homog _ ((mem_mHom_iff _ _).mp hu) h0)), hu⟩
  unfold twoBlockStep modPieceCard
  rw [relIndex_eq_map (aeval (pair x x')).toLinearMap inf_le_right inf_le_right hker]
  have eo : ((twoBlockMOuter x x' c).restrictScalars ℤ ⊓ mHom (FinTwoTypeFamily κ) ![a + 1, b + 1]).map
      (aeval (pair x x')).toLinearMap = _ := hout
  have ei : ((twoBlockMInner x x' l).restrictScalars ℤ ⊓ mHom (FinTwoTypeFamily κ) ![a + 1, b + 1]).map
      (aeval (pair x x')).toLinearMap = _ := hin
  rw [eo, ei, relIndex_map_mulLeft hxc, evPiece_pair, hY1, hY0]
  have e1 : Submodule.span ℤ (Set.range x) * (sec ℤ x a * sec ℤ x' b) = sec ℤ x (a + 1) * sec ℤ x' b := by
    simp only [sec_eq_span_pow]
    ring
  have e2 : Submodule.span ℤ (Set.range x') * (sec ℤ x a * sec ℤ x' b) = sec ℤ x a * sec ℤ x' (b + 1) := by
    simp only [sec_eq_span_pow]
    ring
  rw [e1, e2]
end TwoBlockPieceIndex
end GroundTheory.Heights₂.Heights.HilbertSamuel
