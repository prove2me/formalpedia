-- Prove2me | solution 1 for GlobalTheory.IoExtend.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:58.545507+00:00
-- url     : https://prove2.me/submissions/f6d488f3-010e-43dd-8c2d-9b7e25b7eaf9

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IoExtend
variable {K K' : Type} [Field K] [Field K'] [NumberField K] [NumberField K'] (j : K →+* K')
namespace GlobalTheory.IoExtend
theorem _root_.solution : ∃ (N : ℕ) (e : Fin N → 𝓞 K') (φ : Fin N → K' →+ K),
    (∀ i a x, φ i (j a * x) = a * φ i x) ∧ (∀ x, ∑ i, (e i : K') * j (φ i x) = x) ∧
      ∀ i x, IsIntegral ℤ x → IsIntegral ℤ (φ i x) := by
  classical
  let _ : Algebra K K' := j.toAlgebra
  have : Module.FinitePresentation (𝓞 K) (𝓞 K') := Module.finitePresentation_of_finite _ _
  have : Module.Flat (𝓞 K) (𝓞 K') := inferInstance
  have : Module.Projective (𝓞 K) (𝓞 K') := Module.Flat.projective_of_finitePresentation
  obtain ⟨N, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 K) (𝓞 K')
  have : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  have hl : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K') (nonZeroDivisors (𝓞 K))) K' :=
    IsIntegralClosure.isLocalization (𝓞 K) K K' (𝓞 K')
  have hm : IsLocalizedModule (nonZeroDivisors (𝓞 K)) (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K') K').toLinearMap :=
    isLocalizedModule_iff_isLocalization.2 hl
  let φ : Fin N → K' →ₗ[K] K := fun i =>
    IsLocalizedModule.mapExtendScalars (nonZeroDivisors (𝓞 K)) (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K') K').toLinearMap
      (Algebra.linearMap (𝓞 K) K) K (LinearMap.proj i ∘ₗ g)
  have hφ : ∀ i (y : 𝓞 K'), φ i (y : K') = (g y i : K) := fun i y =>
    IsLocalizedModule.mapExtendScalars_apply_apply (nonZeroDivisors (𝓞 K))
      (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K') K').toLinearMap (Algebra.linearMap (𝓞 K) K) K _ _ |>.trans
      (IsLocalizedModule.map_apply _ _ _ _ y)
  have hs : ∀ i a x, φ i (j a * x) = a * φ i x := fun i a x => (φ i).map_smul a x
  refine ⟨N, fun i => f (Pi.single i 1), fun i => (φ i).toAddMonoidHom, hs, fun x => ?_, fun i x hx => ?_⟩
  · have h0 : ∀ y : 𝓞 K', ∑ i, ((f (Pi.single i 1) : 𝓞 K') : K') * j (φ i y) = y := by
      intro y
      have h1 : y = ∑ i, g y i • f (Pi.single i 1) := by
        conv_lhs => rw [← show f (g y) = y from LinearMap.congr_fun hfg y, pi_eq_sum_univ' (g y), map_sum]
        simp only [map_smul]
      conv_rhs => rw [h1]
      simp only [hφ, map_sum, Algebra.smul_def, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; rfl
    obtain ⟨⟨y, s⟩, hy⟩ := IsLocalizedModule.surj (nonZeroDivisors (𝓞 K))
      (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K') K').toLinearMap x
    have hy' : j ((s : 𝓞 K) : K) * x = (y : K') := by
      rw [← show _ = (y : K') from hy, Submonoid.smul_def, Algebra.smul_def]; rfl
    have hs0 : j ((s : 𝓞 K) : K) ≠ 0 := by
      rw [map_ne_zero]
      exact RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero s.2)
    refine mul_left_cancel₀ hs0 ?_
    rw [hy', ← h0 y, ← hy', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs, map_mul]
    show _ * (_ * j (φ i x)) = _
    ring
  · have := hφ i ⟨x, hx⟩
    show IsIntegral ℤ (φ i x)
    rw [show φ i x = _ from this]
    exact (g _ i).isIntegral_coe
end GlobalTheory.IoExtend
