-- Prove2me | solution 1 for GlobalTheory.HerrClass.onto_and_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:25.021053+00:00
-- url     : https://prove2.me/submissions/5920a6fa-e59d-41a0-9dbe-c58c41a6a0e9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_2e.hex_f7.Thm_GlobalTheory_HerrClass_exists_pair
import Theorems.hex_6d.hex_9e.Thm_GlobalTheory_HerrClass_exists_of_coboundary
import Theorems.hex_f5.hex_50.Thm_GlobalTheory_HerrClass_coc_ext
import Theorems.hex_7e.hex_0b.Thm_GlobalTheory_HerrClass_act_one_tmul
import Theorems.hex_e9.hex_25.Thm_GlobalTheory_HerrClass_phi_one_tmul
import Theorems.hex_9e.hex_00.Thm_GlobalTheory_HerrClass_act_mul
import Theorems.hex_97.hex_f1.Thm_GlobalTheory_HerrClass_phi_act
import Theorems.hex_9b.hex_b7.Thm_GlobalTheory_HerrClass_one_tmul_inj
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
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {S : Sit}
namespace GlobalTheory.HerrClass
theorem _root_.solution (E : S.Comparison₂) (hmul : ∀ g h x, S.gR (g * h) x = S.gR g (S.gR h x))
    (hφ : ∀ g x, S.φR (S.gR g x) = S.gR g (S.φR x))
    (hinj : Function.Injective (algebraMap S.O S.RW)) (hF : FNatW S) (hD : DecW S E)
    (T : LocLat S.G S.Qp S.LL S.O) [T2Space T.V] {G' : Type} [Group G'] [TopologicalSpace G']
    (ι : G' →* S.G) (κ : ↥(Hker S) →* G') (hκ : Continuous κ) (hικ : ∀ h, ι (κ h) = (h : S.G))
    (hι : Function.Injective ι)
    (ρ' : Representation S.LL G' T.V) (hρ : ∀ g x, ρ' g x = T.ρ (ι g) x)
    (L' : Lattice (O := S.O) ρ') (hL : L'.T = T.L.T)
    (Δ : Finset S.W.Gam) (h1Δ : (1 : S.W.Gam) ∈ Δ) (hΔm : ∀ x ∈ Δ, ∀ y ∈ Δ, x * y ∈ Δ)
    (hΔi : ∀ x ∈ Δ, x⁻¹ ∈ Δ) (hl : ∀ δ ∈ Δ, ∃ g, S.W.resΓ (ι g) = δ)
    (hu : IsUnit (Δ.card : S.O)) (γ : S.W.Gam) (hγ : ∃ g, S.W.resΓ (ι g) = γ)
    (hden : ∀ U : Subgroup G', IsClosed (U : Set G') →
      (∀ g, (S.W.resΓ (ι g) ∈ Δ ∨ S.W.resΓ (ι g) = γ) → g ∈ U) → ∀ g, g ∈ U)
    (Z : Submodule S.O (S.W.DD T × S.W.DD T))
    (hZ : ∀ y z, S.W.γD T γ y - y = S.W.φD T z - z →
      (∀ δ ∈ Δ, S.W.γD T δ y = y ∧ S.W.γD T δ z = z) → (y, z) ∈ Z)
    (cl : ↥Z →ₗ[S.O] LatticeCohomology L')
    (hcl : ∀ (pr : ↥Z) (b : TW S.RW T),
      TWmap S.φR T b - b = E.jD T (pr : S.W.DD T × S.W.DD T).1 →
      ∃ c : ↥(latticeCocycles L'), Submodule.Quotient.mk c = cl pr ∧
        ∀ (g : G') (t : ↥T.L.T), (t : T.V) = (c : G' → T.V) g →
          (S.W.resΓ (ι g) ∈ Δ → (1 : S.RW) ⊗ₜ[S.O] t = -(TWact (S.gR (ι g)) T (ι g) b - b)) ∧
          (S.W.resΓ (ι g) = γ → (1 : S.RW) ⊗ₜ[S.O] t =
            E.jD T (pr : S.W.DD T × S.W.DD T).2 - (TWact (S.gR (ι g)) T (ι g) b - b))) :
    Function.Surjective cl ∧ ∀ pr : ↥Z, cl pr = 0 ↔ ∃ m, (∀ δ ∈ Δ, S.W.γD T δ m = m) ∧
      (pr : S.W.DD T × S.W.DD T) = (S.W.φD T m - m, S.W.γD T γ m - m) := by
  have hi := one_tmul_inj hinj T
  have hmem : ∀ (c : ↥(latticeCocycles L')) g, (c : G' → T.V) g ∈ T.L.T := fun c g =>
    hL ▸ c.2.2 g (Set.mem_univ g)
  have hfix : ∀ x : TW S.RW T, (∀ g, (S.W.resΓ.comp ι) g = 1 → TWact (S.gR (ι g)) T (ι g) x = x) ↔
      x ∈ Htl S T := by
    intro x
    constructor
    · intro h g hg
      have := h (κ ⟨g, hg⟩) (by rw [MonoidHom.comp_apply, hικ]; exact hg)
      rwa [hικ] at this
    · intro h g hg
      exact h (ι g) hg
  have decb : ∀ z : TW S.RW T,
      (∀ g, (S.W.resΓ.comp ι) g = 1 → TWact (S.gR (ι g)) T (ι g) z = z) →
      TWmap S.φR T z - z ∈ LinearMap.range (E.jD T) → z ∈ LinearMap.range (E.jD T) :=
    fun z hz => (hD T).2 z ((hfix z).1 hz)
  refine ⟨fun q => ?_, fun pr => ⟨fun h0 => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b₀, -, hb₀⟩ := (hF T).2.2 ⟨fun h => (c : G' → T.V) (κ h),
      ⟨c.2.1.1.comp hκ, fun g h => by
        beta_reduce
        rw [map_mul, c.2.1.2, hρ, hικ]; rfl⟩, fun h _ => hmem c _⟩
    obtain ⟨y, z, b, hb, h1, h2, h3, h4⟩ := exists_pair
      (fun g => TWact (S.gR (ι g)) T (ι g)) (fun g h x => by rw [map_mul, act_mul hmul])
      (TWmap S.φR T) (fun g x => phi_act hφ T _ x) (S.W.resΓ.comp ι) (E.jD T) (E.jD_inj T)
      (S.W.φD T) (S.W.γD T) (E.jD_φ T) (fun g x => E.jD_act T (ι g) x)
      (fun y hy => by
        obtain ⟨d, hd, hd'⟩ := (hD T).1 y ((hfix y).1 hy)
        exact ⟨d, (hfix d).2 hd, hd'⟩)
      decb Δ hΔm hΔi hl hu γ hγ
      (fun g => (1 : S.RW) ⊗ₜ[S.O] (⟨(c : G' → T.V) g, hmem c g⟩ : ↥T.L.T))
      (fun g h => by
        rw [act_one_tmul, ← tmul_add]
        congr 1
        apply Subtype.ext
        change (c : G' → T.V) (g * h) = (c : G' → T.V) g + T.ρ (ι g) ((c : G' → T.V) h)
        rw [c.2.1.2, hρ])
      (fun g => phi_one_tmul T _) b₀
      (fun g hg => by
        refine hb₀ ⟨ι g, hg⟩ _ ?_
        have : κ ⟨ι g, hg⟩ = g := hι (hικ _)
        change _ = (c : G' → T.V) (κ ⟨ι g, hg⟩)
        rw [this])
    obtain ⟨c', hc', hc''⟩ := hcl ⟨(y, z), hZ y z h1 h2⟩ b hb
    refine ⟨⟨(y, z), hZ y z h1 h2⟩, ?_⟩
    rw [← hc']
    congr 1
    apply Subtype.ext
    refine coc_ext T ρ' _ hden _ _ c'.2.1 c.2.1 fun g hg => ?_
    have h5 := hc'' g ⟨_, hmem c' g⟩ rfl
    have h6 : (⟨_, hmem c' g⟩ : ↥T.L.T) = ⟨_, hmem c g⟩ := by
      apply hi
      rcases hg with hg | hg
      · exact (h5.1 hg).trans (h3 g hg).symm
      · exact (h5.2 hg).trans (h4 g hg).symm
    exact congrArg Subtype.val h6
  · obtain ⟨b, -, hb⟩ := (hF T).1 (E.jD T (pr : S.W.DD T × S.W.DD T).1) trivial
    obtain ⟨c, hc, hc'⟩ := hcl pr b hb
    rw [h0, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨t, ht, htc⟩ := hc
    have ht' : t ∈ T.L.T := hL ▸ ht
    have h5 : ∀ g, TWact (S.gR (ι g)) T (ι g) ((1 : S.RW) ⊗ₜ[S.O] (⟨t, ht'⟩ : ↥T.L.T)) -
        (1 : S.RW) ⊗ₜ[S.O] (⟨t, ht'⟩ : ↥T.L.T) =
        (1 : S.RW) ⊗ₜ[S.O] (⟨_, hmem c g⟩ : ↥T.L.T) := by
      intro g
      rw [act_one_tmul, ← tmul_sub]
      congr 1
      apply Subtype.ext
      have h6 : ρ' g t - t = (c : G' → T.V) g := congrFun htc g
      rw [hρ] at h6
      exact h6
    obtain ⟨m, hm, hy, hz⟩ := exists_of_coboundary (fun g => TWact (S.gR (ι g)) T (ι g))
      (TWmap S.φR T) (S.W.resΓ.comp ι) (E.jD T) (E.jD_inj T)
      (S.W.φD T) (S.W.γD T) (E.jD_φ T) (fun g x => E.jD_act T (ι g) x) decb Δ h1Δ hl γ hγ
      _ (pr : S.W.DD T × S.W.DD T).2 b _ hb (phi_one_tmul T ⟨t, ht'⟩)
      (fun g hg => (h5 g).trans ((hc' g ⟨_, hmem c g⟩ rfl).1 hg))
      (fun g hg => (h5 g).trans ((hc' g ⟨_, hmem c g⟩ rfl).2 hg))
    exact ⟨m, hm, Prod.ext hy hz⟩
  · rintro ⟨m, hm, hpr⟩
    obtain ⟨c, hc, hc'⟩ := hcl pr (E.jD T m) (by rw [hpr, map_sub, E.jD_φ])
    have : c = 0 := by
      apply Subtype.ext
      refine coc_ext T ρ' _ hden _ _ c.2.1 (Submodule.zero_mem _) fun g hg => ?_
      have h5 := hc' g ⟨_, hmem c g⟩ rfl
      have h6 : (⟨_, hmem c g⟩ : ↥T.L.T) = 0 := by
        apply hi
        rcases hg with hg | hg
        · refine (h5.1 hg).trans ?_
          rw [← E.jD_act, hm _ hg]; simp
        · refine (h5.2 hg).trans ?_
          rw [← E.jD_act, hg, hpr]; simp
      exact congrArg Subtype.val h6
    rw [← hc, this]; rfl
end GlobalTheory.HerrClass
