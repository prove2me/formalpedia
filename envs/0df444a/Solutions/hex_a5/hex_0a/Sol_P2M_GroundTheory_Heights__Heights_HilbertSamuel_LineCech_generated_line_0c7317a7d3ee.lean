-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_generated_line_0c7317a7d3ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:50:16.005618+00:00
-- url     : https://prove2.me/submissions/2ea46584-9623-40ab-8fea-3fc62be75666

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_ba.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cochain_one_ext_b43ae053d9de
import Theorems.hex_80.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5
import Theorems.hex_27.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellRes_mk_ef08d55baac7
import Theorems.hex_72.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0
import Theorems.hex_04.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_X_mem_cellMon_9a60013d2d26
import Theorems.hex_b6.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_X_pow_afc2fd70958c
import Theorems.hex_5f.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_quotPart_6eaf21abacaa
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}
variable (S)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution : KH.GeneratedV S (⊥ : Ideal (MRingOver S L)) ((1 : ℕ) • fun _ => (1 : ℤ)) := by
  classical
  have h1 : IsMultiHomog (ι := L) (1 : MRingOver S L) (fun _ => 0) := by
    intro m hm k
    rw [mem_support_iff, coeff_one] at hm
    split_ifs at hm with h
    · subst h
      simp
    · exact absurd rfl hm
  intro I
  obtain ⟨i, hi⟩ := I.2.1 ()
  have hmon : Xc S i ∈ KH.cellMon S I.1 := X_mem_cellMon hi
  refine ⟨1, fun _ _ => LocalizedModule.mk (Ideal.Quotient.mk ⊥ (Xc S i)) 1,
    fun _ => LocalizedModule.mk (Ideal.Quotient.mk ⊥ 1) ⟨Xc S i, hmon⟩, fun _ => ⟨?_, ?_⟩, fun _ => ?_, ?_⟩
  · intro J _
    refine Submodule.subset_span ⟨Ideal.Quotient.mk ⊥ (Xc S i), 1, 0, h1, ?_, rfl⟩
    refine mem_quotPart (Xc S i) _ 1 (by simp) ?_
    simpa using isMultiHomog_X_pow (S := S) i 1
  · refine LinearMap.mem_ker.mpr (cochain_one_ext S ?_)
    rw [cechDifferential_fullCell, cellRes_mk S _ _ (cellMonoid_le_fullCell S 0), cellRes_mk S _ _ (cellMonoid_le_fullCell S 1)]
    exact sub_self _
  · refine Submodule.subset_span ⟨Ideal.Quotient.mk ⊥ 1, ⟨Xc S i, hmon⟩, fun _ => 1, ?_,
      mem_quotPart 1 _ 0 (by simp) h1, rfl⟩
    simpa using isMultiHomog_X_pow (S := S) i 1
  · rw [Fin.sum_univ_one, LocalizedModule.mk_mul_mk, map_one, one_mul, mul_one]
    have hq : (Ideal.Quotient.mk ⊥ (Xc S i) : QM S) = (⟨Xc S i, hmon⟩ : KH.cellMon S I.1) • (1 : QM S) := by
      rw [Submonoid.smul_def, Algebra.smul_def, mul_one]
      rfl
    rw [hq, LocalizedModule.mk_cancel]
    exact OreLocalization.one_def.symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
