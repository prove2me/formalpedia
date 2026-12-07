-- Prove2me | solution 2 for GlobalTheory.TopSteps.ChiOne.eq_hom_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:34.058105+00:00
-- url     : https://prove2.me/submissions/d0651c94-85ac-419f-a183-39cfe01ee022

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Theorems.hex_d6.hex_36.Thm_GlobalTheory_TopSteps_ChiOne_exists_cl
import Theorems.hex_1b.hex_71.Thm_GlobalTheory_TopSteps_ChiOne_coefH1_cl
import Theorems.hex_e4.hex_26.Thm_GlobalTheory_TopSteps_ChiOne_cl_sub
import Theorems.hex_4a.hex_4f.Thm_GlobalTheory_TopSteps_ChiOne_eq_zero_of_comb
import Theorems.hex_bb.hex_f5.Thm_GlobalTheory_TopSteps_ChiOne_cl_mem_hom
import Theorems.hex_18.hex_62.Thm_GlobalTheory_TopSteps_ChiOne_isLcHom_unr
import Theorems.hex_92.hex_25.Thm_GlobalTheory_TopSteps_ChiOne_exists_map_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
namespace GlobalTheory.TopSteps.ChiOne
theorem _root_.solution {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [IsLocalRing O]
    (hm : IsLocalRing.maximalIdeal O = Ideal.span {Γ.lam}) [Finite (resK Γ)]
    (I : Subgroup G) (F : G) (ν : G →* Multiplicative ℤ_[l]) (hν : Continuous ν) (hI : ∀ σ ∈ I, ν σ = 1)
    (hF : ν F = Multiplicative.ofAdd 1)
    (A : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      ∃ B : Submodule O (H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤), A X = B)
    (hmap : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X]
      (X' : Type) [AddCommGroup X'] [Module O X'] [Finite X'] (f : X →ₗ[O] X')
      (c : H1 (twCoef (Γ.Wchi 1) Γ.χ₁ X) ⊤),
      (c ∈ A X → coefH1 (Γ.Wchi 1) Γ.χ₁ f c ∈ A X') ∧
      (Function.Injective f → coefH1 (Γ.Wchi 1) Γ.χ₁ f c ∈ A X' → c ∈ A X))
    (hres : ∀ (s : ℕ) (c : Fin s → H1 (twCoef (Γ.Wchi 1) Γ.χ₁ (resK Γ)) ⊤), (∀ a, c a ∈ A (resK Γ)) →
      IndepMod Γ.lam c → s ≤ 1)
    (hunr : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], homModInertia Γ X I ⊆ A X)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] : A X = homModInertia Γ X I := by
  have hmax : (Ideal.span {Γ.lam}).IsMaximal := hm ▸ IsLocalRing.maximalIdeal.isMaximal O
  refine Set.Subset.antisymm ?_ (hunr X)
  intro c hc
  obtain ⟨f, hf, rfl⟩ := exists_cl Γ c
  have hu : IsLcHom (fun g => algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F) :=
    isLcHom_unr ν hν (f F)
  have huI : ∀ g ∈ I, algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F = 0 := by
    intro g hg
    simp [hI g hg]
  set h : G → X := fun g => f g - algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F with hh_eq
  have hh : IsLcHom h := hf.sub hu
  have hhF : h F = 0 := by simp [hh_eq, hF]
  have hclu : cl Γ _ hu ∈ A X := hunr X (cl_mem_hom Γ hu I huI)
  obtain ⟨B, hB⟩ := hsub X
  have hclh : cl Γ h hh ∈ A X := by
    have hd : cl Γ h hh = cl Γ f hf - cl Γ _ hu := cl_sub Γ hf hu
    rw [hB] at hc hclu ⊢
    rw [hd]
    exact B.sub_mem hc hclu
  have hzero : ∀ g, h g = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨g₀, hg₀⟩ := hne
    set Y : Submodule O X := Submodule.span O (Set.range h) with hY_eq
    have hY : ∀ g, h g ∈ Y := fun g => Submodule.subset_span ⟨g, rfl⟩
    set hY' : G → ↥Y := fun g => ⟨h g, hY g⟩ with hY'_eq
    have hYlc : IsLcHom hY' := by
      refine ⟨?_, fun a b => Subtype.ext (hh.2 a b)⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq h).1 hh.1 x] with y hy
      exact Subtype.ext hy
    have : Nontrivial ↥Y := ⟨⟨hY' g₀, 0, fun e => hg₀ (congrArg Subtype.val e)⟩⟩
    obtain ⟨φ, hφ⟩ := exists_map_res hm ↥Y
    have hex : ∃ g, φ (hY' g) ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hφ
      have hle : Y ≤ (LinearMap.ker φ).map Y.subtype := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, rfl⟩
        exact Submodule.mem_map.2 ⟨hY' g, hall g, rfl⟩
      apply LinearMap.ext
      intro y
      obtain ⟨y', hy', hyy⟩ := Submodule.mem_map.1 (hle y.2)
      have hyy' : y' = y := Subtype.ext hyy
      rw [← hyy']
      simpa using hy'
    obtain ⟨g₁, hg₁⟩ := hex
    have hclY : cl Γ hY' hYlc ∈ A ↥Y := by
      refine (hmap ↥Y X Y.subtype (cl Γ hY' hYlc)).2 Y.injective_subtype ?_
      rw [coefH1_cl]
      exact hclh
    have hc1 : cl Γ _ (hYlc.map φ) ∈ A (resK Γ) := by
      have := (hmap ↥Y (resK Γ) φ (cl Γ hY' hYlc)).1 hclY
      rwa [coefH1_cl] at this
    have hu1 : IsLcHom (fun g => algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • (1 : resK Γ)) :=
      isLcHom_unr ν hν 1
    have hc0 : cl Γ _ hu1 ∈ A (resK Γ) :=
      hunr (resK Γ) (cl_mem_hom Γ hu1 I (fun g hg => by simp [hI g hg]))
    have hmk : ∀ a : O, algebraMap O (resK Γ) a = 0 ↔ Γ.lam ∣ a := fun a => by
      rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hle := hres 2 ![cl Γ _ hu1, cl Γ _ (hYlc.map φ)] ?_ ?_
    · omega
    · intro a
      fin_cases a
      · simpa using hc0
      · simpa using hc1
    · intro x hx
      rw [Fin.sum_univ_two] at hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      have hcomb := eq_zero_of_comb Γ hu1 (hYlc.map φ) (x 0) (x 1) hx
      have h0 : Γ.lam ∣ x 0 := by
        have := hcomb F
        have hYF : hY' F = 0 := Subtype.ext hhF
        simp only [hF, toAdd_ofAdd, map_one, hYF, map_zero, Algebra.smul_def, mul_one, mul_zero,
          add_zero] at this
        exact (hmk _).1 this
      have h1 : Γ.lam ∣ x 1 := by
        have := hcomb g₁
        rw [Algebra.smul_def (x 0), (hmk _).2 h0, zero_mul, zero_add, Algebra.smul_def] at this
        exact (hmk _).1 ((mul_eq_zero.1 this).resolve_right hg₁)
      intro a
      fin_cases a
      · simpa using h0
      · simpa using h1
  apply cl_mem_hom Γ hf I
  intro g hg
  have h1 : f g - algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • f F = 0 := hzero g
  rw [sub_eq_zero] at h1
  rw [h1, huI g hg]
end GlobalTheory.TopSteps.ChiOne
