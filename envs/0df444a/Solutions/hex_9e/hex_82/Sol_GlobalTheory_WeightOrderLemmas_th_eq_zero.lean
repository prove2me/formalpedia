-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.th_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:05.44926+00:00
-- url     : https://prove2.me/submissions/bfc85f1f-0357-4f32-97a2-8ee267920118

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_da.hex_1d.Thm_GlobalTheory_WeightOrderLemmas_aeval_scale
import Theorems.hex_6f.hex_35.Thm_GlobalTheory_WeightOrderLemmas_map_val
import Theorems.hex_dd.hex_e1.Thm_GlobalTheory_WeightOrderLemmas_xm_cx
import Theorems.hex_30.hex_9d.Thm_GlobalTheory_WeightOrderLemmas_det_wm_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K} (hP : Deg Prod.fst a P)
    (h0 : aeval (val h (gen K n)) P = 0) : aeval (th h K) P = 0 := by
  let A := FractionRing (MvPolynomial (Lt Ix p q n) K)
  let ι : MvPolynomial (Lt Ix p q n) K →ₐ[K] A := IsScalarTower.toAlgHom K _ A
  have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Lt Ix p q n) K) A
  have hW : ∀ t, IsUnit ((wm p q n K t).map ι).det := by
    intro t
    have := ι.map_det (wm p q n K t)
    rw [AlgHom.mapMatrix_apply] at this
    rw [← this, isUnit_iff_ne_zero]
    exact fun e => det_wm_ne h t (hι (by rw [e, map_zero]))
  let g : Ix → Matrix (Fin n) (Fin n) A := fun t => (xm p q n K t).map ι * ((wm p q n K t).map ι)⁻¹
  have hg : ∀ t, g t * (wm p q n K t).map ι = (xm p q n K t).map ι := fun t =>
    Matrix.nonsing_inv_mul_cancel_right _ _ (hW t)
  have h1 : aeval (val h g) P = 0 := by
    have := map_val h (aeval fun v : Ix × Fin n × Fin n => g v.1 v.2.1 v.2.2) (gen K n) P
    rw [h0, map_zero] at this
    rw [this]
    congr 3
    funext t
    ext b k
    simp [gen]
  let c : Row Ix p q → A := fun r => Sum.elim (fun _ => 1) (fun _ => ((wm p q n K r.1).map ι).det) r.2
  have h2 := aeval_scale hP c (val h g)
  rw [h1, mul_zero] at h2
  apply hι
  rw [map_zero, ← h2, ← AlgHom.comp_apply]
  congr 1
  apply algHom_ext
  rintro ⟨⟨t, i | j⟩, b⟩
  · have := congrFun (congrFun (hg t) b) (cx h i)
    rw [Matrix.mul_apply, Matrix.map_apply, xm_cx, Finset.sum_eq_single (cx h i)] at this
    · simp [th, c, ← this, wm, cx]
    · intro k _ hk
      have hi : ((cx h i : Fin n) : ℕ) < p := i.2
      simp [wm, hk, hi]
    · simp
  · have e : (wm p q n K t * (xm p q n K t).adjugate).map ι = ((wm p q n K t).map ι).det • (g t).adjugate := by
      have e1 := ι.map_adjugate (xm p q n K t)
      simp only [AlgHom.mapMatrix_apply] at e1
      rw [Matrix.map_mul, e1, ← hg, Matrix.adjugate_mul_distrib, ← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc,
        one_mul]
    have := congrFun (congrFun e (cy h j)) b
    simpa [th, c] using this
end GlobalTheory.WeightOrderLemmas
