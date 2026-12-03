-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.VV.orbJ_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:56:09.017059+00:00
-- url     : https://prove2.me/submissions/71d9798f-0e9d-4f90-8fdf-7505d5d33deb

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
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_3e.hex_cc.Thm_Formalism_FourierDecayAlt_P_orbital_integral_indep_choice
import Theorems.hex_09.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_lstg
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_exists_rho
import Theorems.hex_b6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_inj
import Theorems.hex_ba.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_meas
import Theorems.hex_4d.hex_15.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_muRHaar
import Theorems.hex_5b.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_orbJ_law
import Theorems.hex_f2.hex_61.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_muR_conj
import Theorems.hex_5e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_ptMatN_monoP__b18c13a6c4a0
import Theorems.hex_25.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z
import Theorems.hex_e8.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_mul_fix
import Theorems.hex_aa.hex_4b.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_zhat_conj
import Theorems.hex_fe.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_mem_GV_conj
import Theorems.hex_b4.hex_e5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_gf_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6d.hex_73.Thm_Formalism_FourierDecayAlt_P_relevant_points_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.VV
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
namespace Formalism.FourierDecayAlt.P.Dx2.VV
theorem _root_.solution (p : C.LPt) (hp : Formalism.FourierDecayAlt.D.IsLocPt p (r + 1)) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
    (hZ : Zhat k r S.z S.z' γ = Formalism.FourierDecayAlt.D.ptMatN p (r + 1)) (hpos : 0 < Gf k r S.z S.z' γ)
    {hA nA hB nB : B.Mat k r} (hhA : hA ∈ UWset k r S.z) (hnA : nA ∈ Nset k r)
    (hfA : ∀ b, nA *ᵥ fvec k r S.z b = fvec k r S.z b)
    (hhB : hB ∈ UWset k r S.z') (hnB : nB ∈ Nset k r) (hfB : ∀ b, nB *ᵥ fvec k r S.z' b = fvec k r S.z' b)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) :
    CinL S hA hB (Formalism.FourierDecayAlt.D.orbJ S ((hA * nA)⁻¹ * γ * (hB * nB))
        (Formalism.FourierDecayAlt.D.muR S ((hA * nA)⁻¹ * γ * (hB * nB)) (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F) =
      Formalism.FourierDecayAlt.D.orbJ S γ (Formalism.FourierDecayAlt.D.muR S γ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F := by
  obtain ⟨hw, hd⟩ := ptMatN_monoP' p (r + 1) hp.2 hp.1
  set w := hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p with hwdef
  set d := hp.2 ▸ Formalism.FourierDecayAlt.D.ptDiag p with hddef
  have uγ := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hγ
  have hZ1 := zhat_conj S hhA hnA hfA hhB hnB hfB γ
  have hγ1 := mem_GV_conj S hhA hnA hhB hnB hγ
  have hpos1 : 0 < Gf k r S.z S.z' ((hA * nA)⁻¹ * γ * (hB * nB)) := by rw [gf_eq S hZ1]; exact hpos
  have hZw : Zhat k r S.z S.z' γ = C2.monoP w d := hZ.trans hw
  have hZ1w : Zhat k r S.z S.z' ((hA * nA)⁻¹ * γ * (hB * nB)) = C2.monoP w d := hZ1.trans hZw
  have hinj1 := Formalism.FourierDecayAlt.P.Dx2.Rad.u_inj S hγ1 hpos1 hd hZ1w
  have hGood : Formalism.FourierDecayAlt.P.Dx2.Rad.Good S γ w d :=
    ⟨Formalism.FourierDecayAlt.P.Dx2.Rad.exists_rho S hγ hpos hd hZw, Formalism.FourierDecayAlt.P.Dx2.Rad.u_inj S hγ hpos hd hZw,
      fun ρ hρ => Formalism.FourierDecayAlt.P.Dx2.Rad.u_lstg S hγ hpos hd hZw hρ⟩
  have hm := Formalism.FourierDecayAlt.P.Dx2.Rad.rhoF_meas S hγ hd hGood
  have hμ := muR_conj S (std_vector_z S) hhA hnA hhB hnB (mul_fix hhA hfA) uγ w hinj1 hm
  have hrel := Formalism.FourierDecayAlt.P.relevant_points_holds k r Wp Wq S p _ hp hγ1 (hZ1.trans hZ)
  have hhaar := Formalism.FourierDecayAlt.P.Dx2.Rad.muRHaar k r Wp Wq S _ w d hγ1 hd hZ1w
  have hInd : IndepAt S ((hA * nA)⁻¹ * γ * (hB * nB)) (Formalism.FourierDecayAlt.D.muR S ((hA * nA)⁻¹ * γ * (hB * nB)) w) :=
    fun F θ θ' => Formalism.FourierDecayAlt.P.orbital_integral_indep_choice k r Wp Wq S _ _ hrel hhaar F θ θ'
  rw [hμ] at hInd ⊢
  exact orbJ_law S hhA hnA hfA hhB hnB hfB uγ _ hInd F
end Formalism.FourierDecayAlt.P.Dx2.VV
