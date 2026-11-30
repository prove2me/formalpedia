-- Prove2me | solution 1 for GlobalTheory.FrobInt.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:48:01.972098+00:00
-- url     : https://prove2.me/submissions/8e41a603-b033-4f42-a98e-bb73fe055389

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_6a.hex_8c.Thm_GlobalTheory_FrobInt_residue_integral
import Theorems.hex_4e.hex_c4.Thm_GlobalTheory_FrobInt_exists_p_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
variable {l : ℕ} [hl : Fact l.Prime] {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {p q : Type} [Fintype p] [Fintype q]
variable [CharP R l] [CharP K l] [PerfectRing R l] [PerfectRing K l]
namespace GlobalTheory.FrobInt
theorem _root_.solution (S : Matrix p p (WittVector l R)) (S' : Matrix q q (WittVector l R))
    (Z : Matrix p q (WittVector l K)) (Y : Matrix p q (WittVector l R))
    (h : Z.map (WittVector.map (frobenius K l)) =
      S.map (WittVector.map (algebraMap R K)) * Z * S'.map (WittVector.map (algebraMap R K)) +
        Y.map (WittVector.map (algebraMap R K))) :
    ∃ (Z₀ : Matrix p q (WittVector l R)) (Z' : Matrix p q (WittVector l K))
      (Y' : Matrix p q (WittVector l R)),
      Z = Z₀.map (WittVector.map (algebraMap R K)) + (l : WittVector l K) • Z' ∧
      Z'.map (WittVector.map (frobenius K l)) =
      S.map (WittVector.map (algebraMap R K)) * Z' * S'.map (WittVector.map (algebraMap R K)) +
        Y'.map (WittVector.map (algebraMap R K)) := by
  set ι : WittVector l R →+* WittVector l K := WittVector.map (algebraMap R K) with hι
  set φ : WittVector l K →+* WittVector l K := WittVector.map (frobenius K l) with hφ
  set φ' : WittVector l R →+* WittVector l R := WittVector.map (frobenius R l) with hφ'
  have hcomm : ∀ x, φ (ι x) = ι (φ' x) := by
    intro x
    ext n
    simp [hι, hφ, hφ', WittVector.map_coeff, frobenius_def]
  have h0 := residue_integral (l := l) (Z.map WittVector.constantCoeff)
    (S.map WittVector.constantCoeff) (S'.map WittVector.constantCoeff)
    (Y.map WittVector.constantCoeff) (by
      ext a b
      have h1 := congrArg WittVector.constantCoeff (congrFun (congrFun h a) b)
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum,
        map_mul] at h1 ⊢
      simpa [hι, hφ, WittVector.map_coeff, frobenius_def] using h1)
  choose r hr using h0
  let Z₀ : Matrix p q (WittVector l R) := fun a b => WittVector.teichmuller l (r a b)
  have h2 : ∀ a b, ∃ w, Z a b - ι (Z₀ a b) = (l : WittVector l K) * w := by
    intro a b
    apply exists_p_mul
    show WittVector.constantCoeff (Z a b - ι (Z₀ a b)) = 0
    rw [map_sub, sub_eq_zero]
    have := hr a b
    simp only [Matrix.map_apply] at this
    rw [← this]
    simp [hι, Z₀, WittVector.map_coeff]
  choose Z' hZ' using h2
  have hZ : Z = Z₀.map ι + (l : WittVector l K) • Matrix.of Z' := by
    ext1 a b
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← hZ']; ring
  let B : Matrix p q (WittVector l R) := S * Z₀ * S' + Y - Z₀.map φ'
  have hB : B.map ι = (l : WittVector l K) •
      ((Matrix.of Z').map φ - S.map ι * Matrix.of Z' * S'.map ι) := by
    have e1 : (Z₀.map φ').map ι = (Z₀.map ι).map φ := by
      ext1 a b; simp [hcomm]
    have e2 : Z.map φ = (Z₀.map ι).map φ + (l : WittVector l K) • (Matrix.of Z').map φ := by
      rw [hZ]; ext1 a b; simp
    have e3 : B.map ι = S.map ι * Z₀.map ι * S'.map ι + Y.map ι - (Z₀.map ι).map φ := by
      rw [← e1]
      ext1 a b; simp [B, Matrix.mul_apply]
    rw [e2] at h
    rw [e3]
    conv at h => rhs; rw [hZ]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at h
    rw [smul_sub]
    have := eq_sub_of_add_eq h
    rw [this]; abel
  have h3 : ∀ a b, ∃ w, B a b = (l : WittVector l R) * w := by
    intro a b
    apply exists_p_mul
    apply IsFractionRing.injective R K
    have h4 := congrArg WittVector.constantCoeff (congrFun (congrFun hB a) b)
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
      CharP.cast_eq_zero, zero_mul] at h4
    simpa [hι, WittVector.map_coeff] using h4
  choose Y' hY' using h3
  refine ⟨Z₀, Matrix.of Z', Matrix.of Y', hZ, ?_⟩
  ext1 a b
  have h5 := congrFun (congrFun hB a) b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hY', map_mul, map_natCast,
    Matrix.sub_apply] at h5
  have h6 := mul_left_cancel₀ (WittVector.p_nonzero l K) h5
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply] at h6 ⊢
  rw [h6]; ring
end GlobalTheory.FrobInt
