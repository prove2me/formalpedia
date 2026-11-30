-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatJac.det_jac_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:44:05.855304+00:00
-- url     : https://prove2.me/submissions/671a5c46-0059-4e00-b802-328c2b60806d

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
import Theorems.hex_47.hex_bb.Thm_GlobalTheory_PlaceInt_MatJac_isUnit_det_of_const
import Theorems.hex_0d.hex_55.Thm_GlobalTheory_PlaceInt_MatJac_const_blockJ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_7d.hex_c1.Thm_GlobalTheory_FormalMulN_coeff_single_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
variable {R : Type} [CommRing R] {d n : ℕ} (G : FGLaw R d)
namespace GlobalTheory.PlaceInt.MatJac
theorem _root_.solution (ψ : Fin n → Pt R n d) (hψ : ∀ b, Inv G (ψ b)) :
    ∃ U : (PS R n d)ˣ, Matrix.det (Matrix.of fun i j : Fin n × Fin d => pderiv R j (ψ i.1 i.2)) =
      C (Matrix.det (Matrix.of fun p q : Fin n × Fin d =>
        coeff (Finsupp.single q 1) (ψ p.1 p.2))) * (U : PS R n d) := by
  have hψ' : ∀ b, (∀ i, constantCoeff (ψ b i) = 0) ∧ ∀ q : Fin n × Fin d, ∃ u : Fin d → R,
      ∀ a, invD G q (ψ b a) = ∑ l, invJ G (ψ b) a l * C (u l) := hψ
  choose hψ0 u hu using hψ'
  set Jac := Matrix.of fun i j : Fin n × Fin d => pderiv R j (ψ i.1 i.2) with hJac
  set Lm := Matrix.of fun p q : Fin n × Fin d => coeff (Finsupp.single q 1) (ψ p.1 p.2) with hLm
  set Um : Matrix (Fin n × Fin d) (Fin n × Fin d) R := Matrix.of fun p q => u p.1 q p.2 with hUm
  have hpt0 : ∀ b i, constantCoeff ((fun b => pt R d b : Fin n → Pt R n d) b i) = 0 :=
    fun b i => GlobalTheory.DerivEndo.cc_pt b i
  have key : Jac * blockJ G (fun b => pt R d b) =
      blockJ G ψ * (C (σ := Fin n × Fin d) (R := R)).mapMatrix Um := by
    ext i q
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have e1 : ∀ j1 : Fin n, ∑ j2, Jac i (j1, j2) * blockJ G (fun b => pt R d b) (j1, j2) q =
        if j1 = q.1 then ∑ c, pderiv R (j1, c) (ψ i.1 i.2) * invJ G (pt R d j1) c q.2 else 0 := by
      intro j1
      unfold blockJ
      split_ifs with h <;> simp [hJac, h]
    have e2 : ∀ p1 : Fin n, ∑ p2, blockJ G ψ i (p1, p2) *
        (C (σ := Fin n × Fin d) (R := R)).mapMatrix Um (p1, p2) q =
        if i.1 = p1 then ∑ l, invJ G (ψ i.1) i.2 l * C (u i.1 q l) else 0 := by
      intro p1
      unfold blockJ
      split_ifs with h
      · subst h
        simp [hUm]
      · simp [h]
    simp only [e1, e2, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← hu]
    rfl
  have hUpt : IsUnit (blockJ G (fun b => pt R d b)).det :=
    isUnit_det_of_const _ (const_blockJ G hpt0)
  have hUψ : IsUnit (blockJ G ψ).det := isUnit_det_of_const _ (const_blockJ G hψ0)
  have hL : (constantCoeff (σ := Fin n × Fin d) (R := R)).mapMatrix Jac = Lm := by
    ext p q
    simp [hJac, hLm, GlobalTheory.FormalMulN.coeff_single_one]
  have hCU : (constantCoeff (σ := Fin n × Fin d) (R := R)).mapMatrix
      ((C (σ := Fin n × Fin d) (R := R)).mapMatrix Um) = Um := by
    ext p q
    simp
  have hUL : Lm = Um := by
    have := congrArg (constantCoeff (σ := Fin n × Fin d) (R := R)).mapMatrix key
    rw [map_mul, map_mul, const_blockJ G hpt0, const_blockJ G hψ0, hL, hCU, mul_one, one_mul] at this
    exact this
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det] at hdet
  refine ⟨hUψ.unit * hUpt.unit⁻¹, ?_⟩
  have e : Jac.det = Jac.det * (blockJ G (fun b => pt R d b)).det *
      ((hUpt.unit⁻¹ : (PS R n d)ˣ) : PS R n d) := by
    rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [e, hdet, hUL, Units.val_mul, IsUnit.unit_spec]
  ring
end GlobalTheory.PlaceInt.MatJac
