-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.covolume_orthogonal_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:01.854039+00:00
-- url     : https://prove2.me/submissions/29fea013-5b75-41f3-9b40-9055b7c7e383

import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_5b.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCoveringDivisor
import Definitions.hex_94.hex_f1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogBallEstimates
import Theorems.hex_ad.hex_b5.Thm_CompanionTheory_D_gk_RF_PE_exists_extend
import Theorems.hex_88.hex_ce.Thm_CompanionTheory_D_gk_RF_PE_dual_rep
import Theorems.hex_16.hex_c4.Thm_CompanionTheory_D_gk_RF_PE_atV_smul
import Theorems.hex_48.hex_99.Thm_CompanionTheory_D_gk_RF_PE_atV_add
import Theorems.hex_75.hex_09.Thm_CompanionTheory_D_gk_RF_PE_mem_span_int
import Theorems.hex_6d.hex_eb.Thm_CompanionTheory_D_gk_RF_PE_Jm_mulVec
import Theorems.hex_5d.hex_38.Thm_CompanionTheory_D_gk_RF_PE_mem_of_perp_perp
import Theorems.hex_4c.hex_dd.Thm_CompanionTheory_D_gk_RF_PE_norm_le_toV
import Theorems.hex_10.hex_18.Thm_CompanionTheory_D_gk_RF_PE_inner_toV
import Theorems.hex_08.hex_e6.Thm_CompanionTheory_D_gk_RF_PE_IntM_mul
import Theorems.hex_27.hex_56.Thm_CompanionTheory_D_gk_RF_PE_exists_den
import Theorems.hex_5d.hex_da.Thm_CompanionTheory_D_gk_RF_PE_finite_bdd
import Theorems.hex_42.hex_31.Thm_CompanionTheory_D_gk_RF_PE_hf_uMat
import Theorems.hex_2a.hex_fb.Thm_CompanionTheory_D_gk_RF_PE_isIntegral_star
import Theorems.hex_91.hex_06.Thm_CompanionTheory_D_gk_RF_PE_trace_eq
import Theorems.hex_38.hex_fe.Thm_CompanionTheory_D_gk_RF_PE_uMat_inv_mul
import Theorems.hex_df.hex_11.Thm_CompanionTheory_D_gk_RF_PE_uMat_mul_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_69.Thm_PI_Tr2_coverDiv
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
open Matrix NumberField Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S PE
set_option maxHeartbeats 800000
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : Transp → CovPerp := by
  classical
  intro hT I
  obtain ⟨hJ, hs, hh, hperp, -, -, -, -⟩ := hT I
  obtain ⟨D, hD, hdual⟩ := dual_rep I.E I.n
  obtain ⟨c₁, hc₁, hcJ⟩ := exists_den fun p : Fin I.n × Fin I.n => I.J⁻¹ p.1 p.2
  set c : ℕ := D * c₁ with hc
  have hc0 : (0 : ℝ) < c := by have : 0 < c := by positivity
                               exact_mod_cast this
  refine ⟨(Module.finrank ℝ (VR I) + 1) * c, by positivity, fun y W ρ t ht hρ hcov hlong b hb => ?_⟩
  let Λ : (InfinitePlace I.F → Fin I.n → ℂ) →ₗ[ℝ] (InfinitePlace I.F → Fin I.n → ℂ) :=
    { toFun := fun b v => uMat (y v)⁻¹ *ᵥ b v
      map_add' := fun _ _ => funext fun v => mulVec_add _ _ _
      map_smul' := fun r _ => funext fun v => mulVec_smul _ r _ }
  let co : (Fin I.n → 𝓞 I.E) → Fin I.n → I.E := fun u i => u i
  let ι : (Fin I.n → 𝓞 I.E) →ₗ[ℤ] VR I := AddMonoidHom.toIntLinearMap (AddMonoidHom.mk'
    (fun u => toV I (vecAt I y (co u))) fun u u' => by
      rw [← map_add]
      congr 1
      funext v
      rw [show co (u + u') = co u + co u' from rfl]
      simp only [vecAt, atV_add, mulVec_add, Pi.add_apply])
  have hι : ∀ u, ι u = toV I (vecAt I y (co u)) := fun _ => rfl
  let S : Submodule ℤ (Fin I.n → 𝓞 I.E) :=
    { carrier := {u | co u ∈ perp I.J W}
      add_mem' := fun ha hb => (perp I.J W).add_mem ha hb
      zero_mem' := (perp I.J W).zero_mem
      smul_mem' := fun m u hu => by
        have : co (m • u) = (m : I.E) • co u := funext fun i => by simp [co]
        show co (m • u) ∈ perp I.J W
        rw [this]; exact Submodule.smul_mem _ _ hu }
  let X : Submodule ℝ (VR I) := Submodule.span ℝ (S.map ι : Set (VR I))
  let M : Submodule ℤ X := (S.map ι).comap (X.subtype.restrictScalars ℤ)
  have hXP : ∀ b : InfinitePlace I.F → Fin I.n → ℂ, (∀ v, b v ∈ Wv I (perp I.J W) v) → toV I (Λ b) ∈ X := fun b hb => by
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (toV I ∘ₗ Λ) (mem_span_int I hs _ b hb))
    rintro _ ⟨_, ⟨u, hu, huW, rfl⟩, rfl⟩
    exact ⟨fun i => ⟨u i, hu i⟩, huW, rfl⟩
  have hdisc : DiscreteTopology M := by
    refine discreteTopology_of_isOpen_singleton_zero
      (isOpen_singleton_of_finite_mem_nhds 0 (Metric.closedBall_mem_nhds _ one_pos) ?_)
    set K : ℝ := ∑ v, ∑ i, ∑ j, ‖(I.P v * uMat (y v)) i j‖
    have hf1 : {u : Fin I.n → 𝓞 I.E | ∀ i, ∀ v, ‖I.φ v (u i)‖ ≤ K}.Finite :=
      Set.Finite.pi' (t := fun _ : Fin I.n => {a : 𝓞 I.E | ∀ v, ‖I.φ v a‖ ≤ K}) fun _ =>
        ((finite_bdd I hs K).preimage (f := fun a : 𝓞 I.E => (a : I.E)) RingOfIntegers.coe_injective.injOn).subset
          fun a ha => ⟨a.2, ha⟩
    refine Set.Finite.of_finite_image (f := fun m : M => ((m : X) : VR I)) ((hf1.image ι).subset ?_)
      (Subtype.val_injective.comp Subtype.val_injective).injOn
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨u, -, hu⟩ := m.2
    refine ⟨u, fun i v => ?_, hu⟩
    have h1 : ‖vecAt I y (co u)‖ ≤ 1 := (norm_le_toV I _).trans (by
      rw [← hι, hu]; exact mem_closedBall_zero_iff.1 hm)
    have hP : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
    have e : (I.P v * uMat (y v)) *ᵥ vecAt I y (co u) v = fun i => I.φ v (u i) := by
      simp only [vecAt, atV, mulVec_mulVec]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (uMat (y v)), uMat_mul_inv, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hP, one_mulVec]
    rw [← congrFun e i, mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((Finset.single_le_sum (f := fun i => ∑ j, ‖(I.P v * uMat (y v)) i j‖) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun v => ∑ i, ∑ j, ‖(I.P v * uMat (y v)) i j‖)
          (fun _ _ => by positivity) (Finset.mem_univ v))))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ v).trans h1))
  have hJu : IsUnit I.J.det := I.J_det.isUnit
  obtain ⟨m, ⟨u, huS, hu⟩, hm⟩ := PI.Tr2.coverDiv X M hdisc Submodule.span_span_coe_preimage (t / c)
    (by positivity) (fun z hz hz0 => by
      have hX : ∀ u ∈ S, ι u ∈ X := fun u hu => Submodule.subset_span ⟨u, hu, rfl⟩
      let F : S →ₗ[ℤ] ℝ := ((innerₛₗ ℝ (z : VR I)).restrictScalars ℤ) ∘ₗ ι ∘ₗ S.subtype
      have hF : ∀ u, F u ∈ LinearMap.range (Algebra.linearMap ℤ ℝ) := fun u => by
        obtain ⟨k, hk⟩ := hz ⟨ι u, hX u u.2⟩ ⟨u, u.2, rfl⟩
        exact ⟨k, by rw [real_inner_comm] at hk; exact hk.symm⟩
      let e := LinearEquiv.ofInjective (Algebra.linearMap ℤ ℝ) (Int.cast_injective (α := ℝ))
      obtain ⟨g, hg⟩ := exists_extend S (fun k x hx => by
        by_cases hk : k = 0
        · exact Or.inl hk
        · have e1 : co (k • x) = (k : I.E) • co x := funext fun i => by simp [co]
          have h1 : co (k • x) ∈ perp I.J W := hx
          rw [e1] at h1
          have hk' : (k : I.E) ≠ 0 := Int.cast_ne_zero.2 hk
          have h2 : co x ∈ perp I.J W := ((perp I.J W).smul_mem_iff hk').1 h1
          exact Or.inr h2)
        (e.symm.toLinearMap ∘ₗ F.codRestrict _ hF)
      have hgF : ∀ u : S, (g u : ℝ) = ⟪(z : VR I), ι u⟫_ℝ := fun u => by
        rw [hg]
        exact congrArg Subtype.val (e.apply_symm_apply (F.codRestrict _ hF u))
      obtain ⟨cv, hcv, hgc⟩ := hdual g
      set u₀ : Fin I.n → I.E := star (cv ᵥ* I.J⁻¹) with hu₀
      have hu₀f : ∀ u, hf I.J u₀ u = cv ⬝ᵥ u := fun u => by
        rw [hf, hu₀, star_star, dotProduct_mulVec, vecMul_vecMul, Matrix.nonsing_inv_mul _ hJu, vecMul_one]
      have hu₀i : (c : I.E) • u₀ ∈ IntV I := fun i => by
        have : ((c : I.E) • u₀) i = star (∑ j, ((D : I.E) * cv j) * ((c₁ : I.E) * I.J⁻¹ j i)) := by
          rw [Pi.smul_apply, smul_eq_mul, hu₀, Pi.star_apply, ← star_natCast (R := I.E) c, ← star_mul', vecMul,
            dotProduct, Finset.mul_sum, hc]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [this]
        exact isIntegral_star (IsIntegral.sum _ fun j _ => (hcv j).mul (hcJ (j, i)))
      let q : VR I := toV I fun v => Formalism.REAL.Jm (I.ε v) *ᵥ ((2 : ℂ) • vecAt I y u₀ v)
      have hq : ∀ u : S, ⟪q, ι u⟫_ℝ = ⟪(z : VR I), ι u⟫_ℝ := fun u => by
        rw [← hgF, hι, inner_toV]
        have h1 := congrArg (fun r : ℚ => (r : ℝ)) (hgc u)
        simp only [Rat.cast_intCast] at h1
        rw [h1, trace_eq I hs, ← hu₀f]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← hh, ← hf_uMat (y v)⁻¹ (atV I v u₀)]
        simp only [hf, star_smul, smul_dotProduct, vecAt]
        simp [co]
      have hqX : ∀ x ∈ X, ⟪q - z, x⟫_ℝ = 0 := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; rw [inner_sub_left, hq ⟨u, hu⟩, sub_self]
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
        | smul a _ _ h1 => rw [inner_smul_right, h1, mul_zero]
      have hu₀W : (c : I.E) • u₀ ∉ W := fun hW => hz0 (by
        have hW' : u₀ ∈ W := (W.smul_mem_iff (s := (c : I.E)) (by exact_mod_cast hc0.ne')).1 hW
        have h1 : ∀ x ∈ X, ⟪(z : VR I), x⟫_ℝ = 0 := fun x hx => by
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨u, hu, rfl⟩ := hx
            have h2 := hgc u
            rw [← hu₀f, show hf I.J u₀ _ = 0 from hu u₀ hW', map_zero] at h2
            rw [← hgF ⟨u, hu⟩, show g u = 0 by exact_mod_cast h2, Int.cast_zero]
          | zero => simp
          | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
          | smul a _ _ h1 => rw [inner_smul_right, h1, mul_zero]
        exact Subtype.ext (inner_self_eq_zero.1 (h1 _ z.2)))

      let zJ : InfinitePlace I.F → Fin I.n → ℂ := fun v => Formalism.REAL.Jm (I.ε v) *ᵥ fun i => (z : VR I) (v, i)
      let a : InfinitePlace I.F → Fin I.n → ℂ := fun v => (2 : ℂ) • vecAt I y u₀ v - zJ v
      have hqa : q - z = toV I fun v => Formalism.REAL.Jm (I.ε v) *ᵥ a v := PiLp.ext fun p => by
        show (Formalism.REAL.Jm (I.ε p.1) *ᵥ ((2 : ℂ) • vecAt I y u₀ p.1)) p.2 - (z : VR I) p =
          (Formalism.REAL.Jm (I.ε p.1) *ᵥ a p.1) p.2
        simp only [a, zJ, Jm_mulVec, Pi.sub_apply]
        split_ifs <;> ring
      have haW : ∀ v, uMat (y v) *ᵥ a v ∈ Wv I W v := fun v => mem_of_perp_perp _ _ fun b' hb' => by
        rw [← hperp] at hb'
        have h1 : ∀ β : ℂ, (hf (Formalism.REAL.Jm (I.ε v)) (a v) (β • uMat (y v)⁻¹ *ᵥ b')).re = 0 := fun β => by
          have h2 := hqX _ (hXP (Pi.single v (β • b')) fun v' => by
            by_cases h : v' = v
            · subst h; rw [Pi.single_eq_same]; exact Submodule.smul_mem _ _ hb'
            · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _)
          rw [hqa, inner_toV, Finset.sum_eq_single v (fun v' _ h => by
            simp [Λ, Pi.single_eq_of_ne h, hf]) (by simp)] at h2
          simpa only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, mulVec_smul] using h2
        rw [← hf_uMat (y v)⁻¹, mulVec_mulVec, uMat_inv_mul, one_mulVec]
        have h3 := h1 1
        have h4 := h1 Complex.I
        simp only [hf, mulVec_smul, dotProduct_smul, smul_eq_mul, one_mul, Complex.I_mul_re, neg_eq_zero] at h3 h4
        exact Complex.ext h3 h4
      obtain ⟨u', hu'i, hu'W, hu'⟩ := hcov (fun v => ((c : ℂ) / 2) • uMat (y v) *ᵥ a v) fun v =>
        Submodule.smul_mem _ _ (haW v)
      have h5 := hlong ((c : I.E) • u₀ - u') (fun i => (hu₀i i).sub (hu'i i))
        fun h => hu₀W (by simpa using W.add_mem h hu'W)
      have e5 : vecAt I y ((c : I.E) • u₀ - u') = ((fun v => uMat (y v)⁻¹ *ᵥ ((c : ℂ) / 2) • uMat (y v) *ᵥ a v) -
          vecAt I y u') + ((c : ℂ) / 2) • zJ := by
        funext v
        have : (c : I.E) • u₀ - u' = (c : I.E) • u₀ + (-1 : I.E) • u' := by simp [sub_eq_add_neg]
        simp only [this, vecAt, atV_add, atV_smul, mulVec_add, mulVec_smul, mulVec_mulVec, uMat_inv_mul, one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, a, map_natCast, map_neg, map_one]
        module
      have h6 : ‖zJ‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun v =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
          simp only [zJ, Jm_mulVec, norm_mul]
          have : ‖(if I.ε v i = true then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
          rw [this, one_mul]
          exact PiLp.norm_apply_le (z : VR I) (v, i)
      rw [e5] at h5
      have h7 := h5.trans (norm_add_le_of_le hu' (norm_smul_le _ _))
      rw [norm_div, Complex.norm_natCast, Complex.norm_two] at h7
      rw [div_le_iff₀ hc0]
      nlinarith [mul_le_mul_of_nonneg_left h6 hc0.le]) ⟨_, hXP b hb⟩
  refine ⟨co u, fun i => (u i).2, huS, ?_⟩
  refine (norm_le_toV I _).trans (le_trans (le_of_eq ?_) (hm.trans ?_))
  · rw [map_sub, ← hι, hu]; rfl
  · have h1 : (Module.finrank ℝ X : ℝ) ≤ Module.finrank ℝ (VR I) := by exact_mod_cast X.finrank_le
    rw [div_le_div_iff₀ (by positivity) ht, mul_assoc, mul_left_comm (c : ℝ), mul_div_cancel₀ _ hc0.ne']
    nlinarith [(Nat.cast_nonneg (Module.finrank ℝ X) : (0 : ℝ) ≤ _)]
end CompanionTheory.D.gk.RF
