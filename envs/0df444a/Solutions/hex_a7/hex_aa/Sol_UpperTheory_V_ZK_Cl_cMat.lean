-- Prove2me | solution 1 for UpperTheory.V.ZK.Cl.cMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:58.86214+00:00
-- url     : https://prove2.me/submissions/6d33c872-e0a9-4d0b-add3-553957cd82ad

import Definitions.hex_d3.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_CBlockValAlt
import Definitions.hex_93.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_MemPowEqv
import Definitions.hex_23.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_CRes
import Definitions.hex_df.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_ExistsRes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e6.hex_61.Thm_Formalism_HN_QuotientRealization_exists_mat
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_c8.hex_d2.Thm_UpperTheory_V_ZK_Cl_cAct
import Theorems.hex_86.hex_7a.Thm_UpperTheory_V_ZK_Cl_cRes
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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


section
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK UpperTheory.V.ZK.Cl
private theorem exists_res {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    {k : Type} [Field k] (r : 𝓞 F →+* k) (b : 𝓞 L) (hb : r (algebraMap (𝓞 L) (𝓞 F) b) ≠ 0) (σ : F ≃ₐ[L] F) :
    ∃ ρ : locS F b →+* k, ∀ x : locS F b, ResF r (σ x) (ρ x) := by
  obtain ⟨h1, h2, h3, h4⟩ := UpperTheory.V.ZK.Cl.cRes L F k r
  obtain ⟨a1, a2, a3, a4, -⟩ := UpperTheory.V.ZK.Cl.cAct L F
  have hex : ∀ x : locS F b, ∃ u, ResF r (σ x) u := by
    intro x
    refine ((h4 b hb).1 (σ x) fun P hP => ?_).2
    have e : P = actP σ (actP σ⁻¹ P) := by rw [← a2, mul_inv_cancel, a3]
    rw [e, a1]
    exact x.2 _ (by rwa [a4])
  choose f hf using hex
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · refine h1 _ _ _ (hf 1) ?_
    simpa using h2 1
  · intro x y
    refine h1 _ _ _ (hf (x * y)) ?_
    simpa using (h3 _ _ _ _ (hf x) (hf y)).2
  · refine h1 _ _ _ (hf 0) ?_
    simpa using h2 0
  · intro x y
    refine h1 _ _ _ (hf (x + y)) ?_
    simpa using (h3 _ _ _ _ (hf x) (hf y)).1
private theorem exists_mat {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    {I : Type} [Fintype I] [DecidableEq I] (b : 𝓞 L) (g : (I → F) →ₗ[F] (I → F))
    (hg : ∀ x, InLoc b x → InLoc b (g x)) :
    ∃ A : Matrix I I (locS F b), (locS F b).subtype.mapMatrix A = LinearMap.toMatrix' g := by
  refine ⟨fun i j => ⟨g (Pi.single j 1) i, hg _ (fun i' P _ => ?_) i⟩, ?_⟩
  · by_cases h : i' = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
end

set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK UpperTheory.V.ZK.Cl
namespace UpperTheory.V.ZK.Cl
theorem _root_.solution :
    UpperTheory.V.ZK.Cl.CMat := by
  intro L F _ _ _ _ _ I _ k _ r b hb g hg
  classical
  obtain ⟨A, hA⟩ := exists_mat b (g : (I → F) →ₗ[F] (I → F)) fun x hx => (hg x).1 hx
  obtain ⟨B, hB⟩ := exists_mat b (g.symm : (I → F) →ₗ[F] (I → F)) fun x hx =>
    (hg _).2 (by simpa using hx)
  have hinj : Function.Injective ((locS F b).subtype.mapMatrix : Matrix I I (locS F b) → Matrix I I F) := by
    intro X Y h
    ext i j
    exact congrFun (congrFun h i) j
  have hAB : A * B = 1 := by
    apply hinj
    rw [map_mul, hA, hB, ← LinearMap.toMatrix'_comp, map_one]
    simp
  have hBA : B * A = 1 := by
    apply hinj
    rw [map_mul, hA, hB, ← LinearMap.toMatrix'_comp, map_one]
    simp
  have hdet : ((LinearEquiv.det g : Fˣ) : F) = (A.det : locS F b) := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', ← hA, ← RingHom.map_det]
    rfl
  refine ⟨fun P hP => ?_, fun σ => ?_⟩
  · have h1 : ((A.det : locS F b) : F) * (B.det : locS F b) = 1 := by
      rw [← Subring.coe_mul, ← Matrix.det_mul, hAB]; simp
    have h2 := congrArg (P.valuation F) h1
    rw [map_mul, map_one] at h2
    have h3 : P.valuation F ((A.det : locS F b) : F) = 1 :=
      le_antisymm (A.det.2 P hP) (h2.symm.le.trans (mul_le_of_le_one_right' (B.det.2 P hP)))
    rw [ordP, hdet, h3]; simp
  · obtain ⟨ρ, hρ⟩ := exists_res r b hb σ
    obtain ⟨h1, h2, h3, h4⟩ := UpperTheory.V.ZK.Cl.cRes L F k r
    refine ⟨Matrix.toLin'OfInv (M := ρ.mapMatrix B) (M' := ρ.mapMatrix A)
      (by rw [← map_mul, hBA, map_one]) (by rw [← map_mul, hAB, map_one]), ?_, fun w u hw hu i => ?_⟩
    · have := hρ A.det
      rw [← hdet, RingHom.map_det, ← LinearMap.det_toLin'] at this
      unfold Res
      rw [LinearEquiv.coe_det]
      exact this
    · let w' : I → locS F b := fun i => ⟨w i, hw i⟩
      have e1 : u = fun i => ρ (w' i) := funext fun i => h1 _ _ _ (hu i) (hρ (w' i))
      have e2 : g w i = (A.mulVec w' i : locS F b) := by
        have : g w = Matrix.mulVec (LinearMap.toMatrix' (g : (I → F) →ₗ[F] (I → F))) w := by
          simp
        rw [this, ← hA]
        exact (RingHom.map_mulVec (locS F b).subtype A w' i).symm
      have := hρ (A.mulVec w' i)
      rw [← e2, RingHom.map_mulVec] at this
      rw [e1]
      exact this
end UpperTheory.V.ZK.Cl
