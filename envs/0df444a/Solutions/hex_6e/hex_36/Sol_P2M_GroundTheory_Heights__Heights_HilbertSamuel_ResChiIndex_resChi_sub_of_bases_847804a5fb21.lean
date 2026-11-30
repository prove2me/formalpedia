-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resChi_sub_of_bases_847804a5fb21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:07:54.475935+00:00
-- url     : https://prove2.me/submissions/d8eb6959-eae9-434b-95c5-2b90e532008d

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Theorems.hex_e6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_secFun_eq_zero_8d8e5bd28950
import Theorems.hex_30.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_aeval_matSubst_7e86d686b330
import Theorems.hex_8c.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_isHomogeneous_matSubst_4178662e6b8d
import Theorems.hex_49.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_mem_span_rat_sec_4b09d0c43c34
import Theorems.hex_9b.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e4.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_matAct_one_cfa1183ce521
import Theorems.hex_c8.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_inv_of_isInvMat_f6143c19124d
import Theorems.hex_92.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mul_412e6732d6b9
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_16.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_log_relIndex_sub_7cf68de18b31
import Theorems.hex_80.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_det_resGram_fa57c1f1818d
import Theorems.hex_55.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
import Theorems.hex_e2.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_matAct_one_e1dac71caf43
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_b7.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_linIndep_rat_of_isSecBasis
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
theorem _root_.solution (d d' : HSMDatum D Ω κ) (B : Matrix (Ix κ) (Ix κ) ℚ) (hB : IsInvMat B)
    (hx : d'.x = matAct B d.x)
    (hG : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), resGram d' n b = resGram d n fun k => matSubst B (b k))
    (n : ℕ) {r r' : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ} {b' : Fin r' → MvPolynomial (Ix κ) ℚ}
    (hb : IsSecBasis d.x n b) (hb' : IsSecBasis d'.x n b') :
    -(1 / 2) * Real.log (resGram d' n b').det - -(1 / 2) * Real.log (resGram d n b).det =
      latLogIndex d.x d'.x n := by
  classical
  have hli := linIndep_rat_of_isSecBasis hb
  have hli' := linIndep_rat_of_isSecBasis hb'
  obtain ⟨B', hB'B, -⟩ := ChangeOfLattice.exists_inv_of_isInvMat hB
  have hx' : d.x = matAct B' d'.x := by rw [hx, ChangeOfLattice.matAct_mul, hB'B, matAct_one]

  have hspan : ∀ {y : Ix κ → Ω} {s : ℕ} {c : Fin s → MvPolynomial (Ix κ) ℚ}, IsSecBasis y n c →
      Submodule.span ℚ (sec ℤ y n : Set Ω) = Submodule.span ℚ (Set.range fun i => aeval y (c i)) := by
    intro y s c hc
    rw [← hc.2.2, Submodule.span_span_of_tower]
  have hV : Submodule.span ℚ (Set.range fun k => aeval d'.x (b' k)) =
      Submodule.span ℚ (Set.range fun i => aeval d.x (b i)) := by
    apply le_antisymm
    · rw [← hspan hb, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine mem_span_rat_sec B d.x n _ ?_
      rw [← hx, ← hb'.2.2]
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [← hspan hb', Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine mem_span_rat_sec B' d'.x n _ ?_
      rw [← hx', ← hb.2.2]
      exact Submodule.subset_span ⟨k, rfl⟩
  have hrr : r' = r := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hli'
    rw [hV, h1] at h2
    simpa using h2.symm
  subst hrr

  have hmem : ∀ k, aeval d'.x (b' k) ∈ Submodule.span ℚ (Set.range fun i => aeval d.x (b i)) :=
    fun k => hV ▸ Submodule.subset_span ⟨k, rfl⟩
  choose T hT using fun k => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hmem k)
  have hTΩ : ∀ k, aeval d'.x (b' k) = ∑ l, ((Matrix.of T) k l : Ω) * aeval d.x (b l) := fun k => by
    rw [← hT k]
    simp only [Rat.smul_def, Matrix.of_apply]
  have hdet : (Matrix.of T).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv0
    have hrel : ∑ k, v k • aeval d'.x (b' k) = 0 := by
      calc ∑ k, v k • aeval d'.x (b' k)
          = ∑ l, (Matrix.vecMul v (Matrix.of T)) l • aeval d.x (b l) := by
            simp only [← hT, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul,
              Matrix.of_apply]
            exact Finset.sum_comm
        _ = 0 := by rw [hv]; simp
    funext k
    exact linearIndependent_iff'.1 hli' Finset.univ v hrel k (Finset.mem_univ k)

  have hidx : latLogIndex d.x d'.x n = -Real.log |((Matrix.of T).det : ℝ)| := by
    unfold latLogIndex
    rw [← hb.2.2, ← hb'.2.2]
    exact log_relIndex_sub hb.2.1 hb'.2.1 (Matrix.of T) hTΩ hdet

  have hpt : ∀ k, ∀ z ∈ pts (coordIdeal ℤ d.x), secFun (matSubst B (b' k)) z =
      ∑ l, ((Matrix.of T) k l : ℂ) * secFun (b l) z := by
    intro k z hz
    obtain ⟨f, hf, hfb⟩ := hb'.1 k
    have hh : (matSubst B (b' k) - ∑ l, C ((Matrix.of T) k l) * b l).IsHomogeneous n := by
      refine (isHomogeneous_matSubst B (hfb ▸ hf.map _)).sub
        (IsHomogeneous.sum _ _ _ fun l _ => ?_)
      obtain ⟨g, hg, hgb⟩ := hb.1 l
      rw [hgb]
      exact (hg.map _).C_mul _
    have hx0 : aeval d.x (matSubst B (b' k) - ∑ l, C ((Matrix.of T) k l) * b l) = 0 := by
      rw [map_sub, aeval_matSubst, ← hx, hTΩ k]
      simp
    have h0 := secFun_eq_zero hh hx0 hz
    simp only [secFun, map_sub, map_sum, map_mul, map_C, eval_C, eq_ratCast]
      at h0 ⊢
    exact sub_eq_zero.1 h0
  have hchange : resGram d' n b' =
      (Matrix.of T).map (Rat.cast : ℚ → ℝ) * resGram d n b * ((Matrix.of T).map (Rat.cast : ℚ → ℝ)).transpose := by
    rw [hG n _ b']
    exact resGram_change d hb.1 _ (Matrix.of T) hpt

  have hGpos : 0 < (resGram d n b).det := by
    rw [ResSym.det_resGram d hb.1]
    exact (Complex.pos_iff.1 (ResSym.posDef_gram d hb).det_pos).1
  have hTd : ((Matrix.of T).map (Rat.cast : ℚ → ℝ)).det = ((Matrix.of T).det : ℝ) :=
    (RingHom.map_det (Rat.castHom ℝ) (Matrix.of T)).symm
  have hTr : ((Matrix.of T).det : ℝ) ≠ 0 := by exact_mod_cast hdet
  rw [hidx, hchange, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hTd,
    show ((Matrix.of T).det : ℝ) * (resGram d n b).det * ((Matrix.of T).det : ℝ) =
      ((Matrix.of T).det : ℝ) ^ 2 * (resGram d n b).det by ring,
    Real.log_mul (pow_ne_zero 2 hTr) hGpos.ne', Real.log_pow, ← Real.log_abs ((Matrix.of T).det : ℝ)]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
