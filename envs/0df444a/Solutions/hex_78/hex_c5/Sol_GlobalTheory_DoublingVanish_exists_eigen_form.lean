-- Prove2me | solution 1 for GlobalTheory.DoublingVanish.exists_eigen_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:39:43.19981+00:00
-- url     : https://prove2.me/submissions/0eee5f1a-3375-4284-99bb-f1761055c652

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
open GlobalTheory GlobalTheory.DoublingVanish
namespace GlobalTheory.DoublingVanish
theorem _root_.solution {E H : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : E →ₗ[ℂ] H) (hj : Function.Injective j)
    (β : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (v : E) (hv : v ≠ 0) :
    ∃ (c : ℂ) (y : E), y ≠ 0 ∧ ∀ w, β y w = c * inner ℂ (j w) (j y) := by
  classical
  have : Nontrivial E := nontrivial_of_ne v 0 hv
  let Φ : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun y w => inner ℂ (j w) (j y))
    (fun y₁ y₂ w => by simp only [map_add, inner_add_right])
    (fun c y w => by simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul])
    (fun y w₁ w₂ => by simp only [map_add, inner_add_left])
    (fun c y w => by simp only [map_smul, inner_smul_left, smul_eq_mul])
  have hΦ : ∀ y w, Φ y w = inner ℂ (j w) (j y) := fun y w => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : inner ℂ (j y) (j y) = (0 : ℂ) := by rw [← hΦ, hy, LinearMap.zero_apply]
    rw [inner_self_eq_zero] at h1
    exact hj (by rw [h1, map_zero])
  have hsurj : Function.Surjective Φ := by
    intro f
    let K := LinearMap.range j
    have : FiniteDimensional ℂ K := LinearMap.finiteDimensional_range j
    have : CompleteSpace K := FiniteDimensional.complete ℂ K
    let e : E ≃ₗ[ℂ] K := LinearEquiv.ofInjective j hj
    have he : ∀ x, ((e x : K) : H) = j x := fun x => rfl
    let ℓ : K →ₗ[ℂ] ℂ :=
      { toFun := fun x => star (f (e.symm x))
        map_add' := fun x y => by simp only [map_add, star_add]
        map_smul' := fun c x => by
          show star (f (e.symm (c • x))) = c * star (f (e.symm x))
          rw [map_smul, map_smulₛₗ, smul_eq_mul, star_mul', starRingEnd_apply, star_star] }
    let z : K := (InnerProductSpace.toDual ℂ K).symm (LinearMap.toContinuousLinearMap ℓ)
    have hz : ∀ x : K, inner ℂ z x = star (f (e.symm x)) := fun x =>
      InnerProductSpace.toDual_symm_apply
    have h1 : ((z : K) : H) = j (e.symm z) := by rw [← he, LinearEquiv.apply_symm_apply]
    refine ⟨e.symm z, ?_⟩
    ext w
    rw [hΦ, ← h1, ← he w, ← Submodule.coe_inner, ← inner_conj_symm, hz,
      LinearEquiv.symm_apply_apply, starRingEnd_apply, star_star]
  let Ψ : E ≃ₗ[ℂ] (E →ₗ⋆[ℂ] ℂ) := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let A : E →ₗ[ℂ] E := Ψ.symm.toLinearMap ∘ₗ β
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  refine ⟨c, y, hy.2, fun w => ?_⟩
  have h1 : A y = c • y := hy.apply_eq_smul
  have h2 : β y = Φ (A y) := by
    show β y = Ψ (Ψ.symm (β y))
    rw [LinearEquiv.apply_symm_apply]
  rw [h2, h1, map_smul, LinearMap.smul_apply, hΦ, smul_eq_mul]
end GlobalTheory.DoublingVanish
