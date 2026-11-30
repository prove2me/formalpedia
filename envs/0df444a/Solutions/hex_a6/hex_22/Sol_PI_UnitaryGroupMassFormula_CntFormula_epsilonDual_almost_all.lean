-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.epsilonDual_almost_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:36.915582+00:00
-- url     : https://prove2.me/submissions/bbd5da95-51f1-495e-b015-541f43b2ab97

import Mathlib
import Definitions.hex_f4.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
import Definitions.hex_5f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodREp
import Theorems.hex_fd.hex_a4.Thm_PI_UnitaryGroupMassFormula_CntFormula_iotaF_mem_cof
import Theorems.hex_1d.hex_1c.Thm_PI_UnitaryGroupMassFormula_CntFormula_vec_mem_of
import Theorems.hex_b4.hex_e8.Thm_PI_UnitaryGroupMassFormula_CntFormula_iotaE_mem_of_int
import Theorems.hex_aa.hex_d9.Thm_PI_UnitaryGroupMassFormula_CntFormula_alg_mem_O
import Theorems.hex_5e.hex_39.Thm_PI_UnitaryGroupMassFormula_CntFormula_exists_theta
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b0.hex_80.Thm_P2M_PI_ProdFormulaE_Base_trace__E_ac10b5a1a0e1
import Theorems.hex_1a.hex_08.Thm_PI_ProdFormulaE_Base_basisE_apply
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
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : EpDualCof := by
  intro D
  haveI := D.host.isCMField_hostE
  have h2 : Module.finrank D.host.F D.host.E = 2 :=
    (NumberField.IsCMField.isQuadraticExtension D.host.E).finrank_eq_two
  haveI : FiniteDimensional D.host.F D.host.E := Module.finite_of_finrank_eq_succ h2
  obtain ⟨θ, hθ, hθF⟩ := exists_theta D
  have hli : LinearIndependent D.host.F ![(1 : D.host.E), θ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply hθF
      refine ⟨-s / t, ?_⟩
      have hta : algebraMap D.host.F D.host.E t ≠ 0 := (map_ne_zero _).mpr ht
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      rw [map_div₀, map_neg, div_eq_iff hta]
      linear_combination -hst
    subst ht
    simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hst
    exact ⟨hst, rfl⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, h2])
  have hb : ∀ i, b i = ![(1 : D.host.E), θ] i := fun i => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hbint : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    rw [hb]
    fin_cases i
    · exact isIntegral_one
    · exact hθ
  have hdisc : (Algebra.traceMatrix D.host.F b).det ≠ 0 := Algebra.discr_not_zero_of_basis D.host.F b
  have hev : ∀ᶠ p in Filter.cofinite,
      (∀ i j, (D.s.atP p).ιF (Algebra.traceMatrix D.host.F b i j) ∈ 𝒪[(D.s.atP p).Fp]) ∧
        (D.s.atP p).ιF ((Algebra.traceMatrix D.host.F b).det)⁻¹ ∈ 𝒪[(D.s.atP p).Fp] := by
    have h1 : ∀ᶠ p in Filter.cofinite,
        ∀ i j, (D.s.atP p).ιF (Algebra.traceMatrix D.host.F b i j) ∈ 𝒪[(D.s.atP p).Fp] := by
      simp only [Filter.eventually_all]
      exact fun i j => iotaF_mem_cof D _
    exact h1.and (iotaF_mem_cof D _)
  refine hev.mono fun p hp z hz => ?_
  obtain ⟨hT, hTd⟩ := hp
  have hbL : ∀ i, PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 i = (D.s.atP p).ιE (b i) := fun i =>
    PI.ProdFormulaE.Base.basisE_apply (D.s.atP p) b h2 i
  have hM : ∀ i j, Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep
      (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 i * PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 j) =
      (D.s.atP p).ιF (Algebra.traceMatrix D.host.F b i j) := by
    intro i j
    rw [hbL, hbL, ← map_mul, PI.ProdFormulaE.Base.trace_ιE (D.s.atP p) h2, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
  have hdet : ((Algebra.traceMatrix D.host.F b).map (D.s.atP p).ιF).det =
      (D.s.atP p).ιF (Algebra.traceMatrix D.host.F b).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hc := vec_mem_of 𝒪[(D.s.atP p).Fp] ((Algebra.traceMatrix D.host.F b).map (D.s.atP p).ιF)
    (fun i j => hT i j) (by rw [hdet]; exact (map_ne_zero _).mpr hdisc)
    (by rw [hdet, ← map_inv₀]; exact hTd)
    (fun i => (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2).repr z i) (fun j => by
      have hsum : Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep
          (z * PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 j) =
          ∑ i, (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2).repr z i *
            Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep
              (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 i * PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 j) := by
        conv_lhs => rw [← (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2).sum_repr z]
        rw [Finset.sum_mul, map_sum]
        simp only [smul_mul_assoc, map_smul, smul_eq_mul]
      have hmem := hz (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2 j)
        (by rw [hbL]; exact iotaE_mem_of_int D p (hbint j))
      rw [hsum] at hmem
      simp only [hM] at hmem
      simpa [Matrix.vecMul, dotProduct, Matrix.map_apply] using hmem)
  rw [← (PI.ProdFormulaE.Base.basisE (D.s.atP p) b h2).sum_repr z]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (alg_mem_O D p (hc i)) (by rw [hbL]; exact iotaE_mem_of_int D p (hbint i))
end PI.UnitaryGroupMassFormula.CntFormula
