-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.eigenOne_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:48.148433+00:00
-- url     : https://prove2.me/submissions/084dfa53-bdf3-47a4-a548-77df016d56c5

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Definitions.hex_b4.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_CMNorm
import Definitions.hex_1a.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EigenvalueLastLineOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1a.hex_a8.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023
import Theorems.hex_c4.hex_0f.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigA_eq_one_of_cong
import Theorems.hex_58.hex_ba.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigA_exists_common
import Theorems.hex_94.hex_30.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigA_mem_O_of_local
import Theorems.hex_ef.hex_83.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigA_mem_O_of_stable
import Theorems.hex_9d.hex_02.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_Xflag_r
import Theorems.hex_df.hex_47.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_algebraMap_injO
import Theorems.hex_af.hex_ac.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_cong
import Theorems.hex_f6.hex_9a.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_X
import Theorems.hex_5b.hex_c6.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_left
import Theorems.hex_6b.hex_34.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_right
import Theorems.hex_45.hex_07.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_swap
import Theorems.hex_b2.hex_3e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_smulO
import Theorems.hex_81.hex_04.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_symm_mem
import Theorems.hex_5b.hex_20.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_symm_mem_X
import Theorems.hex_87.hex_d6.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_exists_smul_mem
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA PI.UnitaryGroupMassFormula.BetaLUniq.EigB
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {g r : ℕ} {T T' : E} {F : LFlag S r T}
    {F' F'' : LFlag S r T'} (β₁ β₂ : S.V ≃ₗ[E] S.V) (hg : 3 ≤ g)
    (hCM : ∀ μ : E, star μ * μ = 1 → ∀ φ : E →+* ℂ, ‖φ μ‖ = 1)
    (hL : Submodule.IsLattice E Λ) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hFC : IsFixedConv Λ g F)
    (hA' : IsAdmissible Λ g F F') (hA'' : IsAdmissible Λ g F F'')
    (hP1 : IsPair Λ F F' F'' β₁ g) (hP2 : IsPair Λ F F' F'' β₂ g)
    (v : S.V) (hv : v ∈ orth S (Xplus F')) (hvX : v ∉ Xsp F') (hvv : S.hT v v ≠ 0)
    (μ : E) (hμ : β₁.symm (β₂ v) - μ • v ∈ Xsp F') : μ = 1 := by
  obtain ⟨ξ', hA'⟩ := hA'
  obtain ⟨ξ'', hA''⟩ := hA''
  set X' := Xsp F' with hX'
  let γ : S.V →ₗ[E] S.V := (β₁.symm : S.V →ₗ[E] S.V) ∘ₗ (β₂ : S.V →ₗ[E] S.V)
  have hγ : ∀ x, γ x = β₁.symm (β₂ x) := fun x => rfl
  have hγX : ∀ x ∈ X', γ x ∈ X' := by
    intro x hx
    rw [hγ]
    apply symm_mem_X hP1.2.1
    rw [← Xflag_r, ← hP2.2.1 r]
    exact Submodule.mem_map_of_mem (by rw [Xflag_r]; exact hx)
  have hγΛ : ∀ x ∈ Λ, γ x ∈ Λ := by
    intro x hx
    rw [hγ]
    apply symm_mem hP1.1
    have h2 := hP2.1.2
    unfold Formalism.HermitianLatticesTheory.gmap at h2
    rw [← h2]
    exact ⟨x, hx, rfl⟩
  have hiso2 : ∀ x y, S.hT (β₂ x) (β₂ y) = S.hT x y := hP2.1.1
  have hiso1 : ∀ x y, S.hT (β₁.symm x) (β₁.symm y) = S.hT x y := by
    intro x y
    have := hP1.1.1 (β₁.symm x) (β₁.symm y)
    simpa using this.symm
  have hγiso : ∀ x y, S.hT (γ x) (γ y) = S.hT x y := by
    intro x y; rw [hγ, hγ, hiso1, hiso2]
  have hXXplus : X' ≤ Xplus F' := le_sup_left
  have hvo : v ∈ orth S X' := by
    rw [mem_orth] at hv ⊢
    exact fun x hx => hv x (hXXplus hx)
  set x₀ := γ v - μ • v with hx₀
  have hx₀X : x₀ ∈ X' := hμ
  have hγv : γ v = μ • v + x₀ := by rw [hx₀]; abel

  have hstar : star μ * μ = 1 := by
    have h1 := hγiso v v
    rw [hγv] at h1
    have e1 : S.hT x₀ v = 0 := (mem_orth S).mp hvo x₀ hx₀X
    have e2 : S.hT v x₀ = 0 := by rw [hT_swap, e1, star_zero]
    have e3 : S.hT x₀ x₀ = 0 := hT_X F' hx₀X hx₀X
    simp only [map_add, LinearMap.add_apply, hT_smul_left, hT_smul_right, e1, e2, e3] at h1
    have h2 : (star μ * μ - 1) * S.hT v v = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hvv
  have hnorm := hCM μ hstar

  have hqv : (X'.mkQ v) ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hvX
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual E (S.V ⧸ X'), f (X'.mkQ v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hqv ((Module.forall_dual_apply_eq_zero_iff E _).mp h)
  let π : S.V →ₗ[E] E := (f (X'.mkQ v))⁻¹ • (f ∘ₗ X'.mkQ)
  have hπv : π v = 1 := by
    simp only [π, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  have hπX : ∀ x ∈ X', π x = 0 := by
    intro x hx
    simp only [π, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
      (Submodule.Quotient.mk_eq_zero X').mpr hx, Submodule.mkQ_apply, map_zero, mul_zero]
  set W : Submodule E S.V := Submodule.span E {v} ⊔ X' with hW
  have hdec : ∀ y ∈ W, y - π y • v ∈ X' := by
    intro y hy
    obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have : π (c • v + x) = c := by rw [map_add, map_smul, hπv, hπX x hx, smul_eq_mul]; ring
    rw [this]; simpa using hx
  have hWeq : ∀ y ∈ W, y = π y • v + (y - π y • v) := fun y _ => by abel
  have hvW : v ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
  have hXW : X' ≤ W := le_sup_right
  have hγW : ∀ y ∈ W, γ y ∈ W ∧ π (γ y) = μ * π y := by
    intro y hy
    have h1 := hWeq y hy
    have h2 : γ y = (π y * μ) • v + (π y • x₀ + γ (y - π y • v)) := by
      conv_lhs => rw [h1]
      rw [map_add, map_smul, hγv, smul_add, smul_smul]; abel
    constructor
    · rw [h2]
      exact W.add_mem (W.smul_mem _ hvW) (hXW (X'.add_mem (X'.smul_mem _ hx₀X) (hγX _ (hdec y hy))))
    · rw [h2, map_add, map_smul, hπv, map_add, map_smul, hπX _ hx₀X, hπX _ (hγX _ (hdec y hy))]
      simp only [smul_eq_mul]; ring
  have hWo : W ≤ orth S X' := by
    apply sup_le
    · rw [Submodule.span_le]; rintro _ rfl; exact hvo
    · intro x hx; rw [mem_orth]; intro y hy; exact hT_X F' hy hx

  let I : Submodule (𝓞 E) E := (Λ ⊓ toO S W).map (π.restrictScalars (𝓞 E))
  have hmemI : ∀ c, c ∈ I ↔ ∃ y ∈ Λ, y ∈ W ∧ π y = c := by
    intro c
    constructor
    · rintro ⟨y, ⟨hyΛ, hyW⟩, rfl⟩; exact ⟨y, hyΛ, hyW, rfl⟩
    · rintro ⟨y, hyΛ, hyW, rfl⟩; exact ⟨y, ⟨hyΛ, hyW⟩, rfl⟩
  have hIfg : I.FG := by
    have hN : IsNoetherian (𝓞 E) Λ := isNoetherian_of_fg_of_noetherian Λ hL.fg
    have h1 := (IsNoetherian.noetherian ((toO S W).comap Λ.subtype)).map Λ.subtype
    rw [Submodule.map_comap_subtype] at h1
    exact h1.map _
  have hI0 : I ≠ ⊥ := by
    obtain ⟨a, ha, haΛ⟩ := exists_smul_mem S Λ hL v
    intro hbot
    have : π (a • v) ∈ I := (hmemI _).mpr ⟨a • v, haΛ, W.smul_of_tower_mem a hvW, rfl⟩
    rw [hbot, Submodule.mem_bot, smulO, map_smul, hπv, smul_eq_mul, mul_one] at this
    exact ha (algebraMap_injO (this.trans (map_zero _).symm))
  have hμO : InO μ := by
    apply mem_O_of_stable I hI0 hIfg μ
    intro c hc
    obtain ⟨y, hyΛ, hyW, rfl⟩ := (hmemI c).mp hc
    exact (hmemI _).mpr ⟨γ y, hγΛ y hyΛ, (hγW y hyW).1, (hγW y hyW).2⟩
  have hg0 : (g : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hνO : InO ((μ - 1) / (g : E)) := by
    apply mem_O_of_local
    intro P hPm
    by_cases hgP : (g : 𝓞 E) ∈ P
    · let P' : HeightOneSpectrum (𝓞 E) :=
        ⟨P, hPm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hPm (RingOfIntegers.not_isField E)⟩
      have hloc : ∀ c ∈ I, ∃ s : 𝓞 E, s ∉ P ∧
          algebraMap (𝓞 E) E s * ((μ - 1) / (g : E)) * c ∈ I := by
        intro c hc
        obtain ⟨y, hyΛ, hyW, rfl⟩ := (hmemI c).mp hc
        obtain ⟨s, hs, hsm⟩ := cong β₁ β₂ hU hFC hA' hA'' hP1 hP2 P' hgP y hyΛ (hWo hyW)
        obtain ⟨z₁, hz₁, w, hw, hz⟩ := Submodule.mem_sup.mp hsm
        obtain ⟨l, hl, rfl⟩ := mem_gΛ (Λ := Λ) g hz₁
        rw [← hγ y] at hz
        refine ⟨s, hs, (hmemI _).mpr ⟨l, hl, ?_, ?_⟩⟩
        · have hgl : (g : 𝓞 E) • l ∈ W := by
            have : (g : 𝓞 E) • l = s • (γ y - y) - w := by rw [← hz]; abel
            rw [this]
            exact W.sub_mem (W.smul_of_tower_mem s (W.sub_mem (hγW y hyW).1 hyW)) (hXW hw.2)
          have : l = (g : E)⁻¹ • ((g : 𝓞 E) • l) := by
            rw [smulO, map_natCast, smul_smul, inv_mul_cancel₀ hg0, one_smul]
          rw [this]; exact W.smul_mem _ hgl
        · have h1 : π ((g : 𝓞 E) • l) = π (s • (γ y - y)) := by
            rw [← hz, map_add, hπX w hw.2, add_zero]
          rw [smulO, smulO, map_smul, map_smul, map_sub, (hγW y hyW).2, map_natCast,
            smul_eq_mul, smul_eq_mul] at h1
          field_simp
          linear_combination h1
      obtain ⟨s, hs, hsI⟩ := exists_common P I hIfg _ hloc
      refine ⟨s, hs, mem_O_of_stable I hI0 hIfg _ ?_⟩
      intro c hc; exact hsI c hc
    · refine ⟨(g : 𝓞 E), hgP, ?_⟩
      obtain ⟨o, ho⟩ := hμO
      refine ⟨o - 1, ?_⟩
      rw [map_sub, map_one, ho, map_natCast]
      field_simp
  exact eq_one_of_cong μ g hg hnorm hνO
end PI.UnitaryGroupMassFormula.BetaLUniq
