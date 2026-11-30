-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_pair_075748e3dbfb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:50.822788+00:00
-- url     : https://prove2.me/submissions/b75d9822-d432-4bfd-b4e5-4ec2ce53ceec

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
import Theorems.hex_e6.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_mul_le_8fa241e3fe0d
import Theorems.hex_93.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_pow_le_evPiece_574b84dfa5e1
import Theorems.hex_a2.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_prod_pow_mem_pow_d9343d558859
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
theorem _root_.solution (x x' : Ix κ → Ω) (a b : ℕ) :
    evPiece (pair x x') ![a, b] = sec ℤ x a * sec ℤ x' b := by
  apply le_antisymm
  · rw [evPiece, Submodule.map_le_iff_le_comap]
    intro s hs
    have hs' := (mem_mHom_iff _ _).mp hs
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, s.as_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma, Fin.prod_univ_two,
      algebraMap_int_eq, eq_intCast, ← zsmul_eq_mul]
    refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul ?_ ?_)
    · have h0 : ∑ i, μ ⟨0, i⟩ = a := by simpa using hs' μ hμ 0
      rw [sec_eq_span_pow, ← h0]
      refine prod_pow_mem_pow (fun i => ?_) _ _
      exact Submodule.subset_span ⟨⟨(), i⟩, by simp [pair]⟩
    · have h1 : ∑ i, μ ⟨1, i⟩ = b := by simpa using hs' μ hμ 1
      rw [sec_eq_span_pow, ← h1]
      refine prod_pow_mem_pow (fun i => ?_) _ _
      exact Submodule.subset_span ⟨⟨(), i⟩, by simp [pair]⟩
  · have h0 : Submodule.span ℤ (Set.range x) ≤ evPiece (pair x x') (Pi.single 0 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨⟨⟩, i⟩, rfl⟩
      exact Submodule.mem_map.mpr ⟨X ⟨0, i⟩, (mem_mHom_iff _ _).mpr (isMultiHomog_X' (ι := FinTwoTypeFamily κ) 0 i), by simp [pair]⟩
    have h1 : Submodule.span ℤ (Set.range x') ≤ evPiece (pair x x') (Pi.single 1 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨⟨⟩, i⟩, rfl⟩
      exact Submodule.mem_map.mpr ⟨X ⟨1, i⟩, (mem_mHom_iff _ _).mpr (isMultiHomog_X' (ι := FinTwoTypeFamily κ) 1 i), by simp [pair]⟩
    have e : (a • Pi.single 0 1 + b • Pi.single 1 1 : Fin 2 → ℕ) = ![a, b] := by
      funext k
      fin_cases k <;> simp
    rw [sec_eq_span_pow, sec_eq_span_pow, ← e]
    exact (mul_le_mul' (pow_le_evPiece _ h0 a) (pow_le_evPiece _ h1 b)).trans (evPiece_mul_le _ _ _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
