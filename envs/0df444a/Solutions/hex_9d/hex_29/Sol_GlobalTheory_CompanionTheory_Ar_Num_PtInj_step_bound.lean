-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.step_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:30:22.623913+00:00
-- url     : https://prove2.me/submissions/cd3ecf7d-3d12-4fa3-aa29-85f5dae6d064

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_da.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_val_mul_le_of_cyclic_ker
import Theorems.hex_0c.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_mem
import Theorems.hex_81.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_sub
import Theorems.hex_00.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_eig
import Theorems.hex_46.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_on
import Theorems.hex_b5.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_sq_lift
import Theorems.hex_a9.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_sq_res
import Theorems.hex_14.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_sq_stable
import Theorems.hex_50.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_smul_fun
import Theorems.hex_76.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_sq_le_aug
import Theorems.hex_02.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_eig_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_09.hex_d7.Thm_ReciprocityTheory_PGsh_Up_PullbackHopfOrder_mem_augIdeal
import Theorems.hex_31.hex_59.Thm_ReciprocityTheory_PGsh_Up_PullbackHopfOrder_sqIdeal_le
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
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution (hv : v.Integers R) {M : Submodule R (N → C)} (hF : FStable F M)
    (hmul : ∀ f g, f ∈ M → g ∈ M → f * g ∈ M) (χ : MulChar F R) {u : R}
    (hu : algebraMap R C u = (Fintype.card Fˣ : C)⁻¹) (hc : (Fintype.card Fˣ : C) ≠ 0)
    {K₀ K₁ : Submodule F N} (h01 : K₀ ≤ K₁) (a₁ : K₁ → C)
    (ha₁ : a₁ ∈ eig (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ)
    (hker : ∀ g ∈ augIdeal M, (∀ x ∈ K₀, g x = 0) →
      ∃ r : R, ∃ g' ∈ sqIdeal (augIdeal M), ∀ x : K₁,
        proj χ g (x : N) = algebraMap R C r * a₁ x + g' (x : N))
    {x y : NNReal}
    (hB : HasLen v R (OmType (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ) x)
    (hD : HasLen v R (OmType (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))) χ) y)
    (k : R)
    (hk : k • a₁ ∈ sqIdeal (augIdeal (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))))) :
    v (algebraMap R C k) * y ≤ x := by
  have hMR : ∀ r : R, ∀ g ∈ M.toAddSubgroup, (fun x => algebraMap R C r * g x) ∈ M.toAddSubgroup := by
    intro r g hg
    rw [smul_fun]
    exact M.smul_mem r hg
  have hSR : ∀ r : R, ∀ g ∈ (sqIdeal (augIdeal M)).toAddSubgroup,
      (fun x => algebraMap R C r * g x) ∈ (sqIdeal (augIdeal M)).toAddSubgroup := by
    intro r g hg
    rw [smul_fun]
    exact Submodule.smul_mem _ r hg
  let ι : K₀ → K₁ := Submodule.inclusion h01
  let ρ : (K₁ → C) →ₗ[R] (K₀ → C) := LinearMap.funLeft R C ι
  have hρ : ∀ h ∈ eig (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ,
      ρ h ∈ eig (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))) χ := by
    rintro h ⟨⟨g, hg, rfl⟩, he⟩
    exact ⟨⟨g, hg, rfl⟩, fun a x => he a (ι x)⟩
  let E := ρ.restrict hρ
  have hS : ((sqIdeal (augIdeal (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))))).comap
        (eig (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ).subtype) ≤
      ((sqIdeal (augIdeal (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))))).comap
        (eig (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))) χ).subtype).comap E := by
    intro z hz
    refine PullbackHopfOrder.sqIdeal_le ρ (fun _ _ => rfl) ?_ hz
    rintro f hf
    obtain ⟨⟨g, hg, rfl⟩, hf0⟩ := PullbackHopfOrder.mem_augIdeal.1 hf
    exact PullbackHopfOrder.mem_augIdeal.2 ⟨⟨g, hg, rfl⟩, hf0⟩
  let π := Submodule.mapQ _ _ E hS
  refine val_mul_le_of_cyclic_ker hv π (Submodule.Quotient.mk ⟨a₁, ha₁⟩) ?_ ?_ hB hD k ?_
  · intro z
    obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have h0 := eig_zero hh
    obtain ⟨⟨g, hg, rfl⟩, he⟩ := hh
    have g0 : g 0 = 0 := h0
    have hg' : proj χ g ∈ M := proj_mem M.toAddSubgroup χ hu hMR hF hg
    have hmem : LinearMap.funLeft R C (Subtype.val : K₁ → N) (proj χ g) ∈
        eig (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ :=
      ⟨⟨_, hg', rfl⟩, fun a x => proj_eig χ g0 a x⟩
    refine ⟨Submodule.Quotient.mk ⟨_, hmem⟩, ?_⟩
    refine congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext ?_)
    funext x
    exact proj_on χ hc (K₀ : Set N) (fun a x hx => he a ⟨x, hx⟩) x.2
  · intro b hb
    obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hb2 : E ⟨h, hh⟩ ∈ (sqIdeal (augIdeal
        (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))))).comap
        (eig (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))) χ).subtype :=
      (Submodule.Quotient.mk_eq_zero _).1 hb
    have hb' : ρ h ∈ sqIdeal (augIdeal (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N)))) :=
      hb2
    obtain ⟨g2, hg2, e2⟩ := sq_lift (Subtype.val : K₀ → N) rfl M hb'
    have h0 := eig_zero hh
    obtain ⟨⟨g, hg, rfl⟩, he⟩ := hh
    have g0 : g 0 = 0 := h0
    obtain ⟨hg2M, hg20⟩ := PullbackHopfOrder.mem_augIdeal.1 (sq_le_aug hmul hg2)
    obtain ⟨r, g', hg', hr⟩ := hker (g - g2)
      (PullbackHopfOrder.mem_augIdeal.2 ⟨M.sub_mem hg hg2M, by simp [g0, hg20]⟩) (fun x hx => by
        have := congrFun e2 ⟨x, hx⟩
        have h3 : g2 x = g x := this
        simp [h3])
    refine ⟨r, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have hp2 : proj χ g2 ∈ sqIdeal (augIdeal M) :=
      proj_mem (sqIdeal (augIdeal M)).toAddSubgroup χ hu hSR (fun a g hg => sq_stable hF a hg) hg2
    have e3 : LinearMap.funLeft R C (Subtype.val : K₁ → N) g - r • a₁ =
        LinearMap.funLeft R C (Subtype.val : K₁ → N) (g' + proj χ g2) := by
      funext x
      have h4 := hr x
      rw [proj_sub, proj_on χ hc (K₁ : Set N) (fun a x hx => he a ⟨x, hx⟩) x.2] at h4
      have h7 : (r • a₁) x = algebraMap R C r * a₁ x := by
        rw [Pi.smul_apply, Algebra.smul_def]
      show g x - (r • a₁) x = g' x + proj χ g2 x
      rw [h7]
      linear_combination h4
    refine Submodule.mem_comap.2 ?_
    show LinearMap.funLeft R C (Subtype.val : K₁ → N) g - r • a₁ ∈ sqIdeal _
    rw [e3]
    exact sq_res _ rfl M (Submodule.add_mem _ hg' hp2)
  · rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 hk
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
