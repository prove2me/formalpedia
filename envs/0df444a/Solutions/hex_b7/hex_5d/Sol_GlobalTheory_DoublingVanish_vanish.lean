-- Prove2me | solution 1 for GlobalTheory.DoublingVanish.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:06.329292+00:00
-- url     : https://prove2.me/submissions/38db3eb8-f759-42ff-9c0d-48fbb7c13785

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishes
import Theorems.hex_78.hex_c5.Thm_GlobalTheory_DoublingVanish_exists_eigen_form
import Theorems.hex_0f.hex_1d.Thm_GlobalTheory_DoublingVanish_inner_map
import Theorems.hex_06.hex_b7.Thm_GlobalTheory_DoublingVanish_pi_mul
import Theorems.hex_3f.hex_2f.Thm_GlobalTheory_DoublingVanish_inner_left
import Theorems.hex_b0.hex_4f.Thm_GlobalTheory_DoublingVanish_integrable_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_92.Thm_GlobalTheory_HolDS_haar_unimodular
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
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.DoublingVanish
theorem _root_.solution : ∀ (p q : ℕ) (T : GrpData p q) (π₁ π₂ : URep T) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (j₁ : E →ₗ[ℂ] π₁.H) (j₂ : E →ₗ[ℂ] π₂.H), Function.Injective j₂ → (∀ k ∈ T.Kset, ∀ w : E, ∃ w' : E, π₁.π k (j₁ w) = j₁ w' ∧ π₂.π k (j₂ w) = j₂ w') → (∀ U : Submodule ℂ E, (∀ k ∈ T.Kset, ∀ w ∈ U, ∀ w' : E, π₂.π k (j₂ w) = j₂ w' → w' ∈ U) → U = ⊥ ∨ U = ⊤) → ∀ v : E, v ≠ 0 → MeasureTheory.Integrable (fun g => inner ℂ (j₂ v) (π₂.π g (j₂ v))) T.haar → (∀ z : π₁.H, ∫ g, inner ℂ z (π₁.π g (j₁ v)) * star (inner ℂ (j₂ v) (π₂.π g (j₂ v))) ∂T.haar = 0) → (∀ x y u w : E, MeasureTheory.Integrable (fun g => inner ℂ (j₁ x) (π₁.π g (j₁ y)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ w)))) T.haar ∧ ∫ g, inner ℂ (j₁ x) (π₁.π g (j₁ y)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ w))) ∂T.haar = 0) := by
  intro p q T π₁ π₂ E iE mE fE j₁ j₂ hj₂ hK hirr v hv hint h0
  have : T.haar.IsMulRightInvariant := (GlobalTheory.HolDS.haar_unimodular p q T).1
  choose! act hact using hK
  have hj1a : ∀ k ∈ T.Kset, ∀ w, j₁ (act k w) = π₁.π k (j₁ w) := fun k hk w => ((hact k hk w).1).symm
  have hj2a : ∀ k ∈ T.Kset, ∀ w, j₂ (act k w) = π₂.π k (j₂ w) := fun k hk w => ((hact k hk w).2).symm
  have hback : ∀ (σ : URep T) (g : T.G) (x : σ.H), σ.π g (σ.π g⁻¹ x) = x := by
    intro σ g x
    rw [← pi_mul, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply]
  have hback2 : ∀ (σ : URep T) (g : T.G) (x : σ.H), σ.π g⁻¹ (σ.π g x) = x := by
    intro σ g x
    rw [← pi_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_apply]

  have htop : ∀ U : Submodule ℂ E, (∀ k ∈ T.Kset, ∀ w ∈ U, act k w ∈ U) →
      ∀ x : E, x ≠ 0 → x ∈ U → ∀ w, w ∈ U := by
    intro U hU x hx hxU w
    rcases hirr U (fun k hk w hw w' hw' => by
        have : w' = act k w := hj₂ (by rw [← hw', hj2a k hk])
        rw [this]
        exact hU k hk w hw) with h | h
    · rw [h, Submodule.mem_bot] at hxU
      exact absurd hxU hx
    · rw [h]
      exact Submodule.mem_top

  have coef1 : ∀ u, Integrable (fun g => inner ℂ (j₂ u) (π₂.π g (j₂ v))) T.haar := by
    let U0 : Submodule ℂ E :=
      { carrier := {u | Integrable (fun g => inner ℂ (j₂ u) (π₂.π g (j₂ v))) T.haar}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq, map_add, inner_add_left] at hx hy ⊢
          exact hx.add hy
        zero_mem' := by simp
        smul_mem' := by
          intro c x hx
          simp only [Set.mem_ofPred_eq, map_smul, inner_smul_left] at hx ⊢
          exact hx.const_mul _ }
    intro u
    have hu : u ∈ U0 := by
      refine htop U0 (fun k hk w hw => ?_) v hv hint u
      have hw' : Integrable (fun g => inner ℂ (j₂ w) (π₂.π g (j₂ v))) T.haar := hw
      show Integrable (fun g => inner ℂ (j₂ (act k w)) (π₂.π g (j₂ v))) T.haar
      simp only [hj2a k hk, inner_left]
      exact hw'.comp_mul_left k⁻¹
    exact hu

  have coefI : ∀ u w, Integrable (fun g => inner ℂ (j₂ u) (π₂.π g (j₂ w))) T.haar := by
    let U1 : Submodule ℂ E :=
      { carrier := {w | ∀ u, Integrable (fun g => inner ℂ (j₂ u) (π₂.π g (j₂ w))) T.haar}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          intro u
          simp only [map_add, inner_add_right]
          exact (hx u).add (hy u)
        zero_mem' := by simp
        smul_mem' := by
          intro c x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          intro u
          simp only [map_smul, inner_smul_right]
          exact (hx u).const_mul _ }
    intro u w
    have hw : w ∈ U1 := by
      refine htop U1 (fun k hk x hx => ?_) v hv coef1 w
      have hx' : ∀ u', Integrable (fun g => inner ℂ (j₂ u') (π₂.π g (j₂ x))) T.haar := hx
      show ∀ u', Integrable (fun g => inner ℂ (j₂ u') (π₂.π g (j₂ (act k x)))) T.haar
      intro u'
      simp only [hj2a k hk, ← pi_mul]
      exact (hx' u').comp_mul_right k
    exact (hw : ∀ u', Integrable (fun g => inner ℂ (j₂ u') (π₂.π g (j₂ w))) T.haar) u
  have prodI : ∀ (a b : π₁.H) (u w : E),
      Integrable (fun g => inner ℂ a (π₁.π g b) * star (inner ℂ (j₂ u) (π₂.π g (j₂ w)))) T.haar :=
    fun a b u w => integrable_mul π₁ a b (coefI u w)

  have leftI : ∀ (k : T.G) (a b : π₁.H) (c : π₂.H) (w : E),
      ∫ g, inner ℂ (π₁.π k a) (π₁.π g b) * star (inner ℂ (π₂.π k c) (π₂.π g (j₂ w))) ∂T.haar =
      ∫ g, inner ℂ a (π₁.π g b) * star (inner ℂ c (π₂.π g (j₂ w))) ∂T.haar := by
    intro k a b c w
    simp only [inner_left]
    exact integral_mul_left_eq_self
      (fun g => inner ℂ a (π₁.π g b) * star (inner ℂ c (π₂.π g (j₂ w)))) k⁻¹
  have rightI : ∀ k ∈ T.Kset, ∀ (a : π₁.H) (c : π₂.H) (y w : E),
      ∫ g, inner ℂ a (π₁.π g (j₁ (act k y))) * star (inner ℂ c (π₂.π g (j₂ (act k w)))) ∂T.haar =
      ∫ g, inner ℂ a (π₁.π g (j₁ y)) * star (inner ℂ c (π₂.π g (j₂ w))) ∂T.haar := by
    intro k hk a c y w
    simp only [hj1a k hk, hj2a k hk, ← pi_mul]
    exact integral_mul_right_eq_self
      (fun g => inner ℂ a (π₁.π g (j₁ y)) * star (inner ℂ c (π₂.π g (j₂ w)))) k

  have stepA : ∀ (a : π₁.H) (u : E),
      ∫ g, inner ℂ a (π₁.π g (j₁ v)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ v))) ∂T.haar = 0 := by
    let SA : Submodule ℂ E :=
      { carrier := {u | ∀ a : π₁.H,
          ∫ g, inner ℂ a (π₁.π g (j₁ v)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ v))) ∂T.haar = 0}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          intro a
          simp only [map_add, inner_add_left, star_add, mul_add]
          rw [integral_add (prodI a (j₁ v) x v) (prodI a (j₁ v) y v), hx a, hy a, add_zero]
        zero_mem' := by
          simp only [Set.mem_ofPred_eq]
          intro a
          simp
        smul_mem' := by
          intro c x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          intro a
          simp only [map_smul, inner_smul_left, star_mul', starRingEnd_apply, star_star,
            mul_left_comm _ c]
          rw [integral_const_mul, hx a, mul_zero] }
    intro a u
    have hu : ∀ a' : π₁.H,
        ∫ g, inner ℂ a' (π₁.π g (j₁ v)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ v))) ∂T.haar = 0 := by
      refine htop SA (fun k hk w hw => ?_) v hv h0 u
      have hw' : ∀ a' : π₁.H,
          ∫ g, inner ℂ a' (π₁.π g (j₁ v)) * star (inner ℂ (j₂ w) (π₂.π g (j₂ v))) ∂T.haar = 0 := hw
      show ∀ a' : π₁.H,
          ∫ g, inner ℂ a' (π₁.π g (j₁ v)) * star (inner ℂ (j₂ (act k w)) (π₂.π g (j₂ v))) ∂T.haar = 0
      intro a'
      have e1 := leftI k (π₁.π k⁻¹ a') (j₁ v) (j₂ w) v
      rw [hback π₁ k a'] at e1
      rw [hj2a k hk, e1]
      exact hw' _
    exact hu a

  have stepB : ∀ (a : π₁.H) (u y w : E),
      ∫ g, inner ℂ a (π₁.π g (j₁ y)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ w))) ∂T.haar = 0 := by
    intro a u
    let β : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
      (fun y w => ∫ g, inner ℂ a (π₁.π g (j₁ y)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ w))) ∂T.haar)
      (fun y₁ y₂ w => by
        simp only [map_add, inner_add_right, add_mul]
        exact integral_add (prodI a (j₁ y₁) u w) (prodI a (j₁ y₂) u w))
      (fun c y w => by
        simp only [map_smul, inner_smul_right, mul_assoc, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _)
      (fun y w₁ w₂ => by
        simp only [map_add, inner_add_right, star_add, mul_add]
        exact integral_add (prodI a (j₁ y) u w₁) (prodI a (j₁ y) u w₂))
      (fun c y w => by
        simp only [map_smul, inner_smul_right, star_mul', mul_left_comm _ (star c), smul_eq_mul,
          starRingEnd_apply]
        exact integral_const_mul (star c) _)
    have hβ : ∀ y w, β y w =
        ∫ g, inner ℂ a (π₁.π g (j₁ y)) * star (inner ℂ (j₂ u) (π₂.π g (j₂ w))) ∂T.haar :=
      fun y w => rfl
    obtain ⟨c, y₀, hy₀, hc⟩ := exists_eigen_form j₂ hj₂ β v hv
    let U : Submodule ℂ E :=
      { carrier := {y | ∀ w, β y w = c * inner ℂ (j₂ w) (j₂ y)}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          intro w
          rw [map_add β x y, LinearMap.add_apply, hx w, hy w, map_add j₂ x y, inner_add_right, mul_add]
        zero_mem' := by
          simp only [Set.mem_ofPred_eq]
          intro w
          rw [map_zero β, LinearMap.zero_apply, map_zero j₂, inner_zero_right, mul_zero]
        smul_mem' := by
          intro d x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          intro w
          rw [map_smul β d x, LinearMap.smul_apply, hx w, map_smul j₂ d x, inner_smul_right,
            smul_eq_mul, mul_left_comm] }
    have hsurj : ∀ k ∈ T.Kset, ∀ w'', ∃ w, act k w = w'' := by
      intro k hk
      let Ak : E →ₗ[ℂ] E :=
        { toFun := act k
          map_add' := fun x y => hj₂ (by simp only [hj2a k hk, map_add])
          map_smul' := fun d x => hj₂ (by simp only [hj2a k hk, map_smul, RingHom.id_apply]) }
      have hAk : Function.Injective Ak := by
        intro x y hxy
        apply hj₂
        have h1 : π₂.π k (j₂ x) = π₂.π k (j₂ y) := by
          rw [← hj2a k hk, ← hj2a k hk]
          exact congrArg j₂ hxy
        have h2 := congrArg (π₂.π k⁻¹) h1
        rwa [hback2, hback2] at h2
      exact LinearMap.injective_iff_surjective.mp hAk
    have hU : ∀ k ∈ T.Kset, ∀ y ∈ U, act k y ∈ U := by
      intro k hk y hy
      have hy' : ∀ w, β y w = c * inner ℂ (j₂ w) (j₂ y) := hy
      show ∀ w, β (act k y) w = c * inner ℂ (j₂ w) (j₂ (act k y))
      intro w''
      obtain ⟨w, rfl⟩ := hsurj k hk w''
      rw [hβ, rightI k hk, ← hβ, hy' w, hj2a k hk, hj2a k hk, inner_map]
    have hall : ∀ y, y ∈ U := htop U hU y₀ hy₀ hc
    have hvv : β v v = c * inner ℂ (j₂ v) (j₂ v) :=
      (hall v : ∀ w, β v w = c * inner ℂ (j₂ w) (j₂ v)) v
    rw [hβ, stepA a u] at hvv
    have hne : inner ℂ (j₂ v) (j₂ v) ≠ (0 : ℂ) := by
      rw [Ne, inner_self_eq_zero]
      intro h
      exact hv (hj₂ (by rw [h, map_zero]))
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hvv.symm with h | h
      · exact h
      · exact absurd h hne
    intro y w
    rw [← hβ, (hall y : ∀ w, β y w = c * inner ℂ (j₂ w) (j₂ y)) w, hc0, zero_mul]
  intro x y u w
  exact ⟨prodI (j₁ x) (j₁ y) u w, stepB (j₁ x) u y w⟩
end GlobalTheory.DoublingVanish
