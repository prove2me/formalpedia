-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.basis_of_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:23.781593+00:00
-- url     : https://prove2.me/submissions/c392328b-092a-4157-95b2-50937a95b184

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_41.hex_26.Thm_GlobalTheory_TorsionBoundCompare_cmb_bij
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_TorsionBoundCompare_exists_matrices
import Theorems.hex_8c.hex_c0.Thm_GlobalTheory_TorsionBoundCompare_sub_mem_of_gen
import Theorems.hex_84.hex_4b.Thm_GlobalTheory_TorsionBoundCompare_jD_desc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8a.hex_42.Thm_GlobalTheory_TorsionBoundCompare_TWact_smul
import Theorems.hex_81.hex_46.Thm_GlobalTheory_TorsionBoundCompare_jD_sc
import Theorems.hex_f9.hex_75.Thm_P2M_GlobalTheory_TorsionBoundCompare__D_smulA_89a943bc94b3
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
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {Z R RA : Type} [CommRing Z] [CommRing R] [CommRing RA] [Algebra Z O]
    [Algebra Z R] [Algebra O RA] {inclR : RA →ₐ[O] O ⊗[Z] R} {φR : O ⊗[Z] R →ₐ[O] O ⊗[Z] R}
    {gR : G → (O ⊗[Z] R →ₐ[O] O ⊗[Z] R)} {πA : RA}
    (E : EtTie W RA (O ⊗[Z] R) inclR φR gR πA) (A : Subring R)
    (hA : ∀ (lam : O →ₗ[Z] Z) a, cf lam (sc E a) ∈ A) {Y : LocLat G Qp LL O}
    {J ι : Type} [Fintype J] [Fintype ι] (o : Module.Basis J Z O)
include hA o
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (ξ π : R) (hξ : IsUnit ξ) (hQ : ∀ k, sc E (W.Q ^ k) = (1 : O) ⊗ₜ[Z] (ξ ^ k))
    (hπ : sc E letπ = (1 : O) ⊗ₜ[Z] π) (σ : G → R → R)
    (hσ : ∀ g a, gR g ((1 : O) ⊗ₜ[Z] a) = (1 : O) ⊗ₜ[Z] σ g a)
    (hσA : ∀ g, ∀ a ∈ A, σ g a ∈ A ∧ ∃ b ∈ A, σ g a - a = π * b)
    (N : Submodule (LetA O n) (W.DD Y)) (b : Module.Basis ι (LetA O n) ↥N)
    (hli : LinearIndependent (O ⊗[Z] R) fun i => E.jD Y (b i : W.DD Y))
    (hsp : Submodule.span (O ⊗[Z] R) (Set.range fun i => E.jD Y (b i : W.DD Y)) = ⊤) (M₀ h₀ : ℕ)
    (h1 : ∀ x ∈ N, W.Q ^ M₀ • W.φD Y x ∈ N)
    (h2 : ∀ y ∈ N, W.Q ^ h₀ • y ∈ Submodule.span (LetA O n) (W.φD Y '' (N : Set (W.DD Y))))
    (h3 : ∀ g ∈ W.GKs, ∀ x ∈ N, W.γD Y (W.resΓ g) x - x ∈ (Ideal.span {(letπ : LetA O n)}) • N) :
    ∃ (r : ℕ) (m : Fin r → TW (O ⊗[Z] R) Y), Function.Bijective (cmb m) ∧
      (∀ g, W.resΓ g = 1 → ∀ i, TWact (gR g) Y g (m i) = m i) ∧
      (∃ Pm Pi : Matrix (Fin r) (Fin r) R, Pm * Pi = 1 ∧ Pi * Pm = 1 ∧
        (∀ i, TWmap φR Y (m i) = cmb m (Pm i)) ∧ (∀ i j, ξ ^ M₀ * Pm i j ∈ A) ∧
        (∀ i j, ξ ^ h₀ * Pi i j ∈ A)) ∧
      ∀ g ∈ W.GKs, ∀ a : Fin r → R, (∀ j, a j ∈ A) → ∃ a' : Fin r → R, (∀ j, a' j ∈ A) ∧
        TWact (gR g) Y g (cmb m a) - cmb m a = ((1 : O) ⊗ₜ[Z] π : O ⊗[Z] R) • cmb m a' := by
  classical
  let e : Fin (Fintype.card (ι × J)) ≃ ι × J := (Fintype.equivFin _).symm
  let x : Fin (Fintype.card (ι × J)) → W.DD Y := fun k => o (e k).2 • (b (e k).1 : W.DD Y)
  have hx : ∀ k, o (e k).2 • E.jD Y (b (e k).1 : W.DD Y) = E.jD Y (x k) := fun k => (map_smul _ _ _).symm
  have hxN : ∀ k, x k ∈ N := fun k => by
    simp only [x]
    rw [← algebraMap_smul (LetA O n)]
    exact Submodule.smul_mem _ _ (b _).2
  have hn : ∀ y ∈ N, ∃ c : ι → LetA O n, ∑ i, c i • (b i : W.DD Y) = y := fun y hy =>
    ⟨fun i => b.repr ⟨y, hy⟩ i, by
      have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rwa [Submodule.coe_sum] at this⟩
  have hS := fun y hy => jD_desc E A hA o e (fun i => (b i : W.DD Y)) y
    ((Submodule.mem_span_range_iff_exists_fun _).mpr (hn y hy))
  have hbij := cmb_bij o e _ hli hsp
  refine ⟨_, _, hbij, fun g hg k => ?_, exists_matrices A ξ hξ M₀ h₀ _ _ hbij.1 (fun k => ?_) (fun k => ?_),
    fun g hg a ha => sub_mem_of_gen A π (σ g) _ (fun a y => by rw [TWact_smul, hσ]) (hσA g) _
      (fun k => ?_) a ha⟩
  · rw [hx, ← E.jD_act, hg, W.γD_one]
  · obtain ⟨a, ha, ha'⟩ := hS _ (h1 _ (hxN k))
    exact ⟨a, ha, by rw [← ha', hx, jD_sc, hQ, E.jD_φ]⟩
  · obtain ⟨a, ha, ha'⟩ := jD_desc E A hA o e (fun i => W.φD Y (b i : W.DD Y)) _
      ((Submodule.span_le.mpr (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨c, rfl⟩ := hn z hz
        simp only [map_sum, φD_smulA]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, rfl⟩)) : _ ≤ _) (h2 _ (hxN k)))
    refine ⟨a, ha, ?_⟩
    rw [hx, ← hQ, ← jD_sc, ha']
    simp only [E.jD_φ, map_smul]
  · have h4 := h3 g hg _ (hxN k)
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h4
    obtain ⟨y, hy, hy'⟩ := h4
    obtain ⟨a, ha, ha'⟩ := hS y hy
    exact ⟨a, ha, by rw [← ha', hx, ← E.jD_act, ← map_sub, ← hy', jD_sc, hπ]⟩
end GlobalTheory.TorsionBoundCompare
