-- Prove2me | solution 1 for GlobalTheory.Hk3.LatModel.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:32.007645+00:00
-- url     : https://prove2.me/submissions/50393849-c06b-4849-a3f1-7decb62468b0

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.LatModel
open Classical
variable {W G : Type} [AddCommGroup W] [Group G]
namespace GlobalTheory.Hk3.LatModel
theorem _root_.solution (A : AddSubgroup W) (c : W → W → ℂ)
    (hl : ∀ x y z, c (x + y) z = c x z * c y z) (hr : ∀ x y z, c x (y + z) = c x y * c x z)
    (hs : ∀ x, c x x = 1) (h0 : ∀ x, c x 0 = 1) (hA : ∀ u ∈ A, ∀ v ∈ A, c u v = 1)
    (hnd : ∀ z, z ∉ A → ∃ u ∈ A, c z u * c z u ≠ 1)
    (a : G → W → W) (a1 : ∀ x, a 1 x = x) (am : ∀ g h x, a (g * h) x = a g (a h x))
    (aa : ∀ g x y, a g (x + y) = a g x + a g y) (ha : ∀ g x y, c (a g x) (a g y) = c x y) (haA : ∀ g x, a g x ∈ A ↔ x ∈ A) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : W → Module.End ℂ M) (ω : G →* Module.End ℂ M) (s : M),
      s ≠ 0 ∧ ρ 0 = 1 ∧ (∀ x y, ρ x * ρ y = c x y • ρ (x + y)) ∧ (∀ u ∈ A, ρ u s = s) ∧
      Submodule.span ℂ (Set.range fun x => ρ x s) = ⊤ ∧ (∀ g x, ω g * ρ x = ρ (a g x) * ω g) ∧
      (∀ g t, (∀ u ∈ A, ρ u t = t) → ω g t = t) ∧ ∀ x, x ∉ A → ρ x s ∉ Submodule.span ℂ {s} := by
  have mul0 : ∀ x y, rho0 c x * rho0 c y = c x y • rho0 c (x + y) := by
    intro x y; ext f z
    simp [rho0, hl, hr, add_assoc]; ring
  have nrm : ∀ g x, om0 a a1 am g * rho0 c x = rho0 c (a g x) * om0 a a1 am g := by
    intro g x; ext f z
    have h1 : c (a g⁻¹ z) x = c z (a g x) := by
      rw [← ha g, ← am]; simp [a1]
    have h2 : a g⁻¹ (a g x) = x := by rw [← am]; simp [a1]
    simp [rho0, om0, h1, aa, h2]
  have oms : ∀ g, om0 a a1 am g (s0 A) = s0 A := by
    intro g; funext z
    show s0 A (a g⁻¹ z) = s0 A z
    simp only [s0, haA]
  have vac : ∀ u ∈ A, rho0 c u (s0 A) = s0 A := by
    intro u hu; funext z
    show c z u * s0 A (z + u) = s0 A z
    by_cases hz : z ∈ A
    · simp [s0, hz, A.add_mem hz hu, hA z hz u hu]
    · have : z + u ∉ A := fun h => hz (by simpa using A.sub_mem h hu)
      simp [s0, hz, this]
  let N : Submodule ℂ (W → ℂ) := Submodule.span ℂ (Set.range fun x => rho0 c x (s0 A))
  have hρ : ∀ x, ∀ f ∈ N, rho0 c x f ∈ N := by
    intro x f hf
    have : N.map (rho0 c x) ≤ N := by
      rw [Submodule.map_span_le]
      rintro _ ⟨y, rfl⟩
      have := congrArg (fun T => T (s0 A)) (mul0 x y)
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
      rw [this]
      exact N.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    exact this ⟨f, hf, rfl⟩
  have hω : ∀ g, ∀ f ∈ N, om0 a a1 am g f ∈ N := by
    intro g f hf
    have : N.map (om0 a a1 am g) ≤ N := by
      rw [Submodule.map_span_le]
      rintro _ ⟨y, rfl⟩
      have := congrArg (fun T => T (s0 A)) (nrm g y)
      simp only [Module.End.mul_apply, oms] at this
      rw [this]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact this ⟨f, hf, rfl⟩
  have r0 : rho0 c 0 = 1 := by ext f z; simp [rho0, h0]
  have hs0 : s0 A ∈ N := Submodule.subset_span ⟨0, by simp [r0]⟩
  have anti : ∀ x y, c x y * c y x = 1 := by
    intro x y
    have := hs (x + y)
    rw [hl, hr, hr, hs, hs] at this
    simpa using this
  have eqv : ∀ f ∈ N, ∀ u ∈ A, ∀ z, f (z + u) = c z u * f z := by
    intro f hf u hu
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      intro z
      show c (z + u) x * s0 A (z + u + x) = c z u * (c z x * s0 A (z + x))
      by_cases hz : z + x ∈ A
      · have h2 : z + u + x ∈ A := by have := A.add_mem hz hu; rwa [add_right_comm] at this
        have h3 := hA u hu _ hz
        rw [hr] at h3
        have h4 := anti z u
        have h5 : c u x = c z u := by
          calc c u x = (c z u * c u z) * c u x := by rw [h4, one_mul]
            _ = c z u := by rw [mul_assoc, h3, mul_one]
        simp [s0, hz, h2, hl, h5]; ring
      · have h2 : z + u + x ∉ A := fun h => hz (by have := A.sub_mem h hu; rwa [show z + u + x - u = z + x by abel] at this)
        simp [s0, hz, h2]
    | zero => intro z; simp
    | add f g _ _ h1 h2 => intro z; simp [h1 z, h2 z, mul_add]
    | smul r f _ h1 => intro z; simp [h1 z]; ring
  refine ⟨N, inferInstance, inferInstance, fun x => (rho0 c x).restrict (hρ x),
    { toFun := fun g => (om0 a a1 am g).restrict (hω g), map_one' := ?_, map_mul' := ?_ }, ⟨s0 A, hs0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext f z; simp
  · intro g h; ext f z; simp
  · intro h
    have := congrFun (congrArg Subtype.val h) 0
    simp [s0] at this
  · ext f z; simp [r0]
  · intro x y; refine LinearMap.ext fun f => Subtype.ext ?_
    exact congrArg (fun T => T f.1) (mul0 x y)
  · intro u hu; exact Subtype.ext (vac u hu)
  · apply Submodule.map_injective_of_injective N.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    rfl
  · intro g x; refine LinearMap.ext fun f => Subtype.ext ?_
    exact congrArg (fun T => T f.1) (nrm g x)
  · rintro g ⟨t, ht⟩ hv
    have hv' : ∀ u ∈ A, ∀ z, c z u * t (z + u) = t z := fun u hu z => congrFun (congrArg Subtype.val (hv u hu)) z
    have ht0 : t = t 0 • s0 A := by
      funext z
      by_cases hz : z ∈ A
      · have := eqv t ht z hz 0
        rw [hA 0 A.zero_mem z hz] at this
        simpa [s0, hz] using this
      · obtain ⟨u, hu, hne⟩ := hnd z hz
        have h1 := hv' u hu z
        rw [eqv t ht u hu, ← mul_assoc] at h1
        have : t z = 0 := by
          by_contra h
          exact hne (mul_right_cancel₀ h (by rw [h1, one_mul]))
        simp [s0, hz, this]
    apply Subtype.ext
    show om0 a a1 am g t = t
    rw [ht0, map_smul, oms]
  · intro x hx h
    obtain ⟨r, hr'⟩ := Submodule.mem_span_singleton.1 h
    have h1 := congrFun (congrArg Subtype.val hr') (-x)
    have hx' : -x ∉ A := fun h => hx (by simpa using A.neg_mem h)
    have h2 : c (-x) x ≠ 0 := left_ne_zero_of_mul_eq_one (anti _ _)
    change r * s0 A (-x) = c (-x) x * s0 A (-x + x) at h1
    simp [s0, hx'] at h1
    exact h2 h1.symm
end GlobalTheory.Hk3.LatModel
