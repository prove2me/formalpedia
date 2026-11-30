-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.VV.frame_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:12:16.315852+00:00
-- url     : https://prove2.me/submissions/5e846788-2992-4c66-a69d-b7188cbc12ea

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_e3.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_N
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_21.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_self_alt
import Theorems.hex_39.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_m0_mulVec_invariant
import Theorems.hex_4b.hex_a0.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_orthoProj_m0_intertwine
import Theorems.hex_ec.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_perp
import Theorems.hex_07.hex_04.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_cs
import Theorems.hex_66.hex_cd.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_lastI
import Theorems.hex_3d.hex_80.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_cast_or_last
import Theorems.hex_95.hex_ce.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_cs
import Theorems.hex_e8.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_mul_fix
import Theorems.hex_aa.hex_4b.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_zhat_conj
import Theorems.hex_dd.hex_fa.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_free_of_fix
import Theorems.hex_9b.hex_ec.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_uw_parts
import Theorems.hex_21.hex_d4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_prW_sinv
import Theorems.hex_ef.hex_81.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_unit_c
import Theorems.hex_31.hex_ef.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cofR_conj
import Theorems.hex_b9.hex_f3.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cofL_eq
import Theorems.hex_fb.hex_d9.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cofR_free
import Theorems.hex_ac.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cofL_free
import Theorems.hex_6a.hex_e6.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_ext_basis
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.VV
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
namespace Formalism.FourierDecayAlt.P.Dx2.VV
theorem _root_.solution (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (hbase : Formalism.FourierDecayAlt.D.IsBaseFrame S ν' m₀)
    {σ : B.Mat k r} (hσU : σ ∈ UH (Hpk k r))
    (hE3 : ∀ x, inWb k r x → herm (Hpk k r) x S.z' = 0 → herm (Hpk k r) x ν' = 0 → σ *ᵥ x = x)
    (hE2 : ∀ g ∈ UH (Hpk k r), (∀ a : Fin r, g *ᵥ ee k r a = ee k r a ∧ g *ᵥ es k r a = es k r a) →
        g *ᵥ S.z' = S.z' → g *ᵥ ν' = ν' → σ * g = g * σ)
    (hγe : m₀ * σ ∈ B.GV k r) (hDe : Formalism.FourierDecayAlt.D.IsDFrame S ν' m₀ (m₀ * σ))
    (hdet : (Zhat k r S.z S.z' (m₀ * σ)).det ≠ 0)
    {hA nA hB nB : B.Mat k r} (hhA : hA ∈ UWset k r S.z) (hnA : nA ∈ Nset k r)
    (hfA : ∀ b, nA *ᵥ fvec k r S.z b = fvec k r S.z b)
    (hhB : hB ∈ UWset k r S.z') (hnB : nB ∈ Nset k r) (hfB : ∀ b, nB *ᵥ fvec k r S.z' b = fvec k r S.z' b)
    (hD1 : Formalism.FourierDecayAlt.D.IsDFrame S ν' m₀ ((hA * nA)⁻¹ * (m₀ * σ) * (hB * nB))) :
    hA⁻¹ * (m₀ * σ) * hB = m₀ * σ := by
  obtain ⟨hν, hνz, hνν, ⟨hmU, hmfix⟩, hmz⟩ := hbase
  have hme : ∀ a : Fin r, m₀ *ᵥ ee k r a = ee k r a := fun a => (hmfix a a.isLt).1
  have hms : ∀ a : Fin r, m₀ *ᵥ es k r a = es k r a := fun a => (hmfix a a.isLt).2
  have hz := S.z_mem
  have hz' := S.z'_mem
  have hzz : herm (Hpk k r) S.z S.z ≠ 0 := by
    rw [herm_self_alt]; simp only [ne_eq, neg_eq_zero, Complex.ofReal_eq_zero]; exact S.T_pos.ne'
  have hz'z' : herm (Hpk k r) S.z' S.z' ≠ 0 := by
    rw [herm_self_alt]; simp only [ne_eq, neg_eq_zero, Complex.ofReal_eq_zero]; exact S.T'_pos.ne'
  set μ := Real.sqrt (Tz k r S.z' / Tz k r S.z) with hμdef
  have hμ : 0 < μ := Real.sqrt_pos.2 (div_pos S.T'_pos S.T_pos)
  set γe := m₀ * σ with hγedef
  have hZ1 := zhat_conj S hhA hnA hfA hhB hnB hfB γe
  have uA := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hhA.1
  have uB := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hhB.1
  have vA := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_N hnA
  have vB := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_N hnB
  have sA : IsUnit (hA * nA).det := by rw [Matrix.det_mul]; exact uA.mul vA
  have sB : IsUnit (hB * nB).det := by rw [Matrix.det_mul]; exact uB.mul vB
  have uγ := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hγe
  have um := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hmU
  have hsfA := mul_fix hhA hfA
  have hsfB := mul_fix hhB hfB
  obtain ⟨hAiU, hAie, hAis, hAiz⟩ := uw_parts (WeylGroupFacts.uw_inv hhA)
  obtain ⟨hBiU, hBie, hBis, hBiz⟩ := uw_parts (WeylGroupFacts.uw_inv hhB)
  have hinv : ((hA * nA)⁻¹ * γe * (hB * nB))⁻¹ = (hB * nB)⁻¹ * γe⁻¹ * (hA * nA) := by
    rw [Matrix.mul_inv_rev ((hA * nA)⁻¹ * γe) (hB * nB), Matrix.mul_inv_rev (hA * nA)⁻¹ γe,
      Matrix.nonsing_inv_nonsing_inv _ sA]
    simp only [Matrix.mul_assoc]

  have ha : hA⁻¹ *ᵥ (m₀ *ᵥ ν') = m₀ *ᵥ ν' := by
    obtain ⟨a1, ha1, h1⟩ := hD1.1
    obtain ⟨ae, hae, he⟩ := hDe.1
    rw [cofR_conj S hsfB hZ1, prW_sinv hz hzz hhA hnA (cofR_free S γe), he, hZ1, Matrix.mulVec_smul] at h1
    have hne : ((ae : ℂ) * (Zhat k r S.z S.z' γe).det) ≠ 0 := mul_ne_zero (by exact_mod_cast hae.ne') hdet
    have hc : hA⁻¹ *ᵥ (m₀ *ᵥ ν') = ((a1 / ae : ℝ) : ℂ) • (m₀ *ᵥ ν') := by
      have := congrArg (fun v => ((ae : ℂ) * (Zhat k r S.z S.z' γe).det)⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      rw [this]; congr 1; push_cast; field_simp
    exact unit_c (by rw [herm_m0_mulVec_invariant m₀ hmU, hνν]) _ (div_pos ha1 hae)
      (by rw [herm_m0_mulVec_invariant _ hAiU, herm_m0_mulVec_invariant m₀ hmU, hνν]) hc

  have hb : hB⁻¹ *ᵥ ν' = ν' := by
    obtain ⟨a1, ha1, h1⟩ := hD1.2.1
    obtain ⟨ae, hae, he⟩ := hDe.2.1
    have hcl : (hA * nA) *ᵥ Formalism.FourierDecayAlt.D.cofL S γe = Formalism.FourierDecayAlt.D.cofL S γe := by
      unfold Formalism.FourierDecayAlt.D.cofL; rw [Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hsfA]
    rw [cofL_eq S hZ1, hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcl,
      prW_sinv hz' hz'z' hhB hnB (cofL_free S hγe), he, hZ1, Matrix.mulVec_smul] at h1
    have hcd : conj (Zhat k r S.z S.z' γe).det ≠ 0 := by simpa using hdet
    have hne : ((ae : ℂ) * conj (Zhat k r S.z S.z' γe).det) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hae.ne') hcd
    have hc : hB⁻¹ *ᵥ ν' = ((a1 / ae : ℝ) : ℂ) • ν' := by
      have := congrArg (fun v => ((ae : ℂ) * conj (Zhat k r S.z S.z' γe).det)⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      rw [this]; congr 1; push_cast; field_simp
    exact unit_c hνν _ (div_pos ha1 hae) (by rw [herm_m0_mulVec_invariant _ hBiU, hνν]) hc

  have hc : ∀ w, inWb k r w → herm (Hpk k r) w S.z' = 0 → herm (Hpk k r) w ν' = 0 →
      hA⁻¹ *ᵥ (m₀ *ᵥ w) = m₀ *ᵥ (hB⁻¹ *ᵥ w) := by
    intro w hw hwz hwν
    have hσw := hE3 w hw hwz hwν
    have hγw : γe⁻¹ *ᵥ (m₀ *ᵥ w) = w := by
      have : γe *ᵥ w = m₀ *ᵥ w := by rw [hγedef, ← Matrix.mulVec_mulVec, hσw]
      rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uγ, Matrix.one_mulVec]
    have hG := Formalism.FourierDecayAlt.P.unitary_group_closed k r
    have hsAiU : (hA * nA)⁻¹ ∈ UH (Hpk k r) := hG.inv_mem _ (hG.mul_mem _ hhA.1 _ hnA.1)
    have hfAi : ∀ b, fvec k r S.z b = (hA * nA)⁻¹ *ᵥ fvec k r S.z b := by
      intro b; conv_rhs => rw [← hsfA b]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ sA, Matrix.one_mulVec]
    have hzeq : S.z = ((μ : ℂ))⁻¹ • (m₀ *ᵥ S.z') := by
      have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
      rw [hmz, smul_smul, inv_mul_cancel₀ hμ', one_smul]
    have hu : ∀ a, herm (Hpk k r) ((hA * nA)⁻¹ *ᵥ (m₀ *ᵥ w)) (fvec k r S.z a) = 0 ∧
        herm (Hpk k r) ((hA * nA)⁻¹ *ᵥ (m₀ *ᵥ w)) (((hA * nA)⁻¹ * γe * (hB * nB)) *ᵥ fvec k r S.z' a) = 0 := by
      intro a
      constructor
      · rw [hfAi a, herm_m0_mulVec_invariant _ hsAiU]
        rcases cast_or_last a with ha' | ⟨a', rfl⟩
        · subst ha'; rw [fvec_lastI, hzeq, B2x4.herm_smul_right, herm_m0_mulVec_invariant m₀ hmU, hwz, mul_zero]
        · rw [fvec_cs, ← hme a', herm_m0_mulVec_invariant m₀ hmU, herm_ee, wb_esI hw]
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsfB a, herm_m0_mulVec_invariant _ hsAiU, hγedef,
          ← Matrix.mulVec_mulVec, herm_m0_mulVec_invariant m₀ hmU, ← hσw, herm_m0_mulVec_invariant σ hσU]
        rcases cast_or_last a with ha' | ⟨a', rfl⟩
        · subst ha'; rw [fvec_lastI, hwz]
        · rw [fvec_cs, herm_ee, wb_esI hw]
    have h3 := hD1.2.2 _ hu
    have hm0w : ∀ a : Fin r, (m₀ *ᵥ w) (esI k r a) = 0 := free_of_fix hmU hme (fun a => wb_esI hw a)
    rw [prW_sinv hz hzz hhA hnA hm0w, orthoProj_m0_intertwine m₀ hmU hme hms hz hz' μ hμ.ne' hmz hz'z' w, prW_perp hw hwz] at h3
    have hγ1u : ((hA * nA)⁻¹ * γe * (hB * nB))⁻¹ *ᵥ ((hA * nA)⁻¹ *ᵥ (m₀ *ᵥ w)) = (hB * nB)⁻¹ *ᵥ w := by
      rw [hinv, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ sA, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hγw]
    rw [hγ1u, prW_sinv hz' hz'z' hhB hnB (fun a => wb_esI hw a), prW_perp hw hwz] at h3
    exact h3

  have hd : hA⁻¹ * m₀ = m₀ * hB⁻¹ := by
    apply ext_basis hz' hν hz'z' hνz hνν
    · intro a; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hme, hAie, hBie, hme]
    · intro a; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hms, hAis, hBis, hms]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmz, hBiz, hmz, Matrix.mulVec_smul, hAiz]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, hb]
    · intro w hw hwz hwν; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact hc w hw hwz hwν
  have hBν : hB *ᵥ ν' = ν' := by
    conv_lhs => rw [← hb]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ uB, Matrix.one_mulVec]
  have hcomm := hE2 hB hhB.1 (fun a => hhB.2.1 a) hhB.2.2 hBν
  calc hA⁻¹ * (m₀ * σ) * hB = (hA⁻¹ * m₀) * (σ * hB) := by simp only [Matrix.mul_assoc]
    _ = (m₀ * hB⁻¹) * (hB * σ) := by rw [hd, hcomm]
    _ = m₀ * (hB⁻¹ * hB) * σ := by simp only [Matrix.mul_assoc]
    _ = m₀ * σ := by rw [Matrix.nonsing_inv_mul _ uB, Matrix.mul_one]
end Formalism.FourierDecayAlt.P.Dx2.VV
