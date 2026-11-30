-- Prove2me | solution 1 for GlobalTheory.ChooseForms.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:42:36.231977+00:00
-- url     : https://prove2.me/submissions/7a9da7be-03c0-457c-b7fd-e26538cbbcba

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
import Theorems.hex_b1.hex_07.Thm_GlobalTheory_ChooseForms_exists_comb
import Theorems.hex_b9.hex_4c.Thm_GlobalTheory_ChooseForms_val_comb
import Theorems.hex_46.hex_a2.Thm_GlobalTheory_ChooseForms_kerOn_open
import Theorems.hex_ad.hex_e8.Thm_GlobalTheory_ChooseForms_kerOn_normal
import Theorems.hex_8b.hex_aa.Thm_GlobalTheory_ChooseForms_val_of_mem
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
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {K : Type} [Field K] [TopologicalSpace K] [DiscreteTopology K] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {r : ℕ}
variable {ρ : Representation K Γ (Fin r → K)}
variable {ρ' : Representation K Γ (Fin r → K)} (cj : Γ →* Γ) (hcj : Continuous cj) (ε : Γ → K)
  (hε : ∀ g v w, ρ g v ⬝ᵥ ρ' g w = ε g * (v ⬝ᵥ w)) (hεc : ∀ g, ε (cj g) = ε g)
  (L : Subgroup Γ) (ho : IsOpen (L : Set Γ)) (hn : L.Normal) (hc : ∀ g ∈ L, cj g ∈ L)
  (hL : ∀ g ∈ L, ρ g = 1) (hL' : ∀ g ∈ L, ρ' g = 1)
omit [IsTopologicalGroup Γ]
include hcj hε hεc ho hn hc hL hL'
namespace GlobalTheory.ChooseForms
theorem _root_.solution {n n' : ℕ} (x : Fin n → Z1 ρ) (y : Fin n' → Z1 ρ') (w : Fin n → Fin n' → K)
    (hw : ∀ c : Fin n → Fin n' → K, (∀ h ∈ L, ∑ a, ∑ b, c a b * fm cj (x a) (y b) h = 0) → ∑ a, ∑ b, c a b * w a b = 0) :
    ∃ (h : Fin (n * n') → Γ) (U : Subgroup Γ), (∀ a, h a ∈ L) ∧ IsOpen (U : Set Γ) ∧ U.Normal ∧
      ∀ (R : ℕ) (φ : Fin R → Γ), (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) →
        ∃ c : Fin R → K, ∀ (x₀ : Z1 ρ) (y₀ : Z1 ρ') (α : Fin n → K) (β : Fin n' → K),
          (Submodule.Quotient.mk x₀ : H1 ρ) = ∑ a, α a • (Submodule.Quotient.mk (x a) : H1 ρ) →
          (Submodule.Quotient.mk y₀ : H1 ρ') = ∑ a, β a • (Submodule.Quotient.mk (y a) : H1 ρ') →
          ∑ b, c b * fm cj x₀ y₀ (φ b) = ∑ a, ∑ b, α a * β b * w a b := by
  classical
  obtain ⟨m, j, d, hm, hd⟩ := exists_comb (fun (t : L) a b => fm cj (x a) (y b) t) w
    fun c hc => hw c fun h hh => hc ⟨h, hh⟩
  refine ⟨fun k => if hk : k.1 < m then (j ⟨k.1, hk⟩ : Γ) else 1,
    L ⊓ ((⨅ a, kerOn L hL (x a) ⊓ (kerOn L hL (x a)).comap cj) ⊓
      ⨅ a, kerOn L hL' (y a) ⊓ (kerOn L hL' (y a)).comap cj), fun k => ?_, ?_, ?_, fun R φ hφ => ?_⟩
  · dsimp only
    split_ifs
    · exact (j _).2
    · exact L.one_mem
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_comap]
    exact ho.inter ((isOpen_iInter_of_finite fun a => (kerOn_open hL ho _).inter ((kerOn_open hL ho _).preimage hcj)).inter
      (isOpen_iInter_of_finite fun a => (kerOn_open hL' ho _).inter ((kerOn_open hL' ho _).preimage hcj)))
  · refine ⟨fun u hu g => ?_⟩
    simp only [Subgroup.mem_inf, Subgroup.mem_iInf] at hu ⊢
    exact ⟨hn.conj_mem u hu.1 g,
      fun a => ⟨(kerOn_normal hL hn _).conj_mem u (hu.2.1 a).1 g, ((kerOn_normal hL hn _).comap cj).conj_mem u (hu.2.1 a).2 g⟩,
      fun a => ⟨(kerOn_normal hL' hn _).conj_mem u (hu.2.2 a).1 g, ((kerOn_normal hL' hn _).comap cj).conj_mem u (hu.2.2 a).2 g⟩⟩
  · choose bb g hg using fun k : Fin m => hφ (Fin.castLE hm k)
    simp only [Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap,
      map_mul, map_inv] at hg
    have hφL : ∀ k, φ (bb k) ∈ L := fun k => by
      have h1 := L.mul_mem (hg k).1 (j k).2
      rw [inv_mul_cancel_right] at h1
      simpa [mul_assoc] using hn.conj_mem _ h1 (g k)⁻¹
    have hfm : ∀ k a b, fm cj (x a) (y b) (j k) = ε (g k) * fm cj (x a) (y b) (φ (bb k)) := fun k a b => by
      unfold fm
      rw [val_of_mem hL (x a) (hφL k) ((hg k).2.1 a).1, val_of_mem hL (x a) (hc _ (hφL k)) ((hg k).2.1 a).2,
        val_of_mem hL' (y b) (hφL k) ((hg k).2.2 b).1, val_of_mem hL' (y b) (hc _ (hφL k)) ((hg k).2.2 b).2,
        hε, hε, hεc, mul_sub]
    refine ⟨fun b => ∑ k with bb k = b, d k * ε (g k), fun x₀ y₀ α β hx hy => ?_⟩
    have h1 : ∑ b, (∑ k with bb k = b, d k * ε (g k)) * fm cj x₀ y₀ (φ b) =
        ∑ k, d k * ε (g k) * fm cj x₀ y₀ (φ (bb k)) := by
      rw [← Finset.sum_fiberwise Finset.univ bb]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.1 hk).2]
    have h2 : ∀ h ∈ L, fm cj x₀ y₀ h = ∑ a, ∑ b, α a * β b * fm cj (x a) (y b) h := fun h hh => by
      unfold fm
      rw [val_comb hx (hL _ hh), val_comb hx (hL _ (hc _ hh)), val_comb hy (hL' _ hh), val_comb hy (hL' _ (hc _ hh))]
      simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    simp only [h2 _ (hφL _), hd, hfm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
end GlobalTheory.ChooseForms
