-- Prove2me | solution 1 for PI.TCS.admissible_stable_under_frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:46:04.201313+00:00
-- url     : https://prove2.me/submissions/e8bf5ce4-81c8-48a7-9c17-455f9bf5fef4

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ba.hex_ff.Thm_P2M_PI_TCS_localization_map__4ddcdf43ee91
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul
import Theorems.hex_55.hex_0a.Thm_PI_TCS_approx
import Theorems.hex_d0.hex_5f.Thm_PI_TCS_coe_mem_locInt
import Theorems.hex_89.hex_f7.Thm_PI_TCS_frE_add
import Theorems.hex_33.hex_ac.Thm_PI_TCS_frE_map
import Theorems.hex_18.hex_09.Thm_PI_TCS_frE_mul
import Theorems.hex_c1.hex_70.Thm_PI_TCS_frame_mem_locP
import Theorems.hex_41.hex_a4.Thm_PI_TCS_gsmem
import Theorems.hex_97.hex_0d.Thm_PI_TCS_gsmul_map
import Theorems.hex_ac.hex_f8.Thm_PI_TCS_mul_mem_locInt
import Theorems.hex_51.hex_5a.Thm_PI_TCS_smul_mem_locP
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
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TCS
theorem _root_.solution {T T' : E} (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (x F₂ : LFlag S r T')
    (hFz : F.fl.z ∈ Λ) (hFc : IsFixedConv Λ g F) (hxz : x.fl.z ∈ Λ) (hxc : IsFixedConv Λ g x)
    (hadm : IsAdmissible Λ g F x) (n : S.V ≃ₗ[E] S.V) (hn : n ∈ NLam Λ F) (m : S.V ≃ₗ[E] S.V)
    (hm : m ∈ NLam Λ x) (hfr : ∀ a, frame F₂ a = n (m (frame x a))) : IsAdmissible Λ g F F₂ := by
  obtain ⟨ξ, hξl, hξd, hξm⟩ := hadm
  have hnΛ : ∀ y ∈ Λ, n y ∈ Λ := by
    intro y hy
    rw [← hn.1.2]
    exact Submodule.mem_map_of_mem hy
  obtain ⟨B, hBU, hBf, hBi⟩ := coef Λ g F hFz hFc n hn
  obtain ⟨A, hAU, hAf, hAi⟩ := coef Λ g x hxz hxc m hm
  let Ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) E := ξ.map (fun t => (t : E))
  have hΞU : UT Ξ := ⟨fun a b h => by simp [Ξ, hξl a b h], fun a => by simp [Ξ, hξd a]⟩
  let M := B * (Ξ * A)
  have hMU : UT M := hBU.mul (hΞU.mul hAU)
  have hMi : ∀ P : HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal →
      ∀ a b, (haveI := P.isPrime; M a b ∈ locInt P.asIdeal) := by
    intro P hP
    haveI := P.isPrime
    exact mul_mem_locInt (hBi P hP) (mul_mem_locInt (fun a b => coe_mem_locInt _ (ξ a b)) (hAi P hP))
  have happ : ∀ a b, ∃ c : 𝓞 E, ∀ P : HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal →
      ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ w : 𝓞 E, (s : E) * ((c : E) - M a b) = ((g : 𝓞 E) : E) * w :=
    fun a b => approx _ _ (fun P hP => hMi P hP a b)
  choose c hc using happ
  let ξ' : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E) :=
    fun a b => if b < a then 0 else if a = b then 1 else c a b
  refine ⟨ξ', fun a b h => by simp [ξ', h], fun a => by simp [ξ'], fun b P hP => ?_⟩
  haveI := P.isPrime
  let ε : Fin (r + 1) → S.V := fun a => frame x a - frE (frame F) Ξ a
  have hε : ∀ a, ε a ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ) := fun a => hξm a P hP
  have hxε : frame x = fun a => frE (frame F) Ξ a + ε a := by
    funext a; simp [ε]
  have e1 : n (frE (frE (frame F) Ξ) A b) = frE (frame F) M b := by
    rw [frE_mul, frE_map, show (fun a => n (frame F a)) = frE (frame F) B from funext hBf, frE_mul]
  have key : frame F₂ b = frE (frame F) M b + n (frE ε A b) := by
    rw [hfr, hAf, hxε, frE_add, map_add, e1]
  have hdiff : frame F₂ b - frameAct (frame F) ξ' b =
      n (frE ε A b) + ∑ a, (M a b - (ξ' a b : E)) • frame F a := by
    rw [key]
    simp only [frE, frameAct, sub_smul, Finset.sum_sub_distrib]
    abel
  show frame F₂ b - frameAct (frame F) ξ' b ∈ _
  rw [hdiff]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun a _ => ?_)
  · refine localization_map₂ n (gsmul_map n hnΛ) ?_
    exact Submodule.sum_mem _ fun a _ => smul_mem_locP (hAi P hP a b) (hε a)
  · rcases lt_trichotomy a b with h | rfl | h
    · have hξ' : ξ' a b = c a b := by simp [ξ', not_lt.mpr h.le, h.ne]
      obtain ⟨s, hs, w, hw⟩ := hc a b P hP
      rw [hξ']
      refine gsmem (w := -w) hs ?_ (frame_mem_locP Λ g F hFz hFc P hP a)
      push_cast at hw ⊢
      linear_combination -hw
    · simp [ξ', hMU.2 a]
    · simp [ξ', h, hMU.1 a b h]
end PI.TCS
