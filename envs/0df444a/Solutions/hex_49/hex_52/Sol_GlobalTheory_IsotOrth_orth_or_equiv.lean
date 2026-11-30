-- Prove2me | solution 1 for GlobalTheory.IsotOrth.orth_or_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:59.804055+00:00
-- url     : https://prove2.me/submissions/64a186f1-0508-4bd8-9b66-90aeef5b4863

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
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
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.IsotOrth
theorem _root_.solution (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    {X X' : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    (σ : G → Module.End ℂ X) (σ' : G → Module.End ℂ X')
    (hirr : ∀ W : Submodule ℂ X, (∀ g, ∀ f ∈ W, σ g f ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr' : ∀ W : Submodule ℂ X', (∀ g, ∀ f ∈ W, σ' g f ∈ W) → W = ⊥ ∨ W = ⊤)
    (Φ : X →ₗ[ℂ] V) (Φ' : X' →ₗ[ℂ] V) (hΦ : ∀ g f, Φ (σ g f) = ρ g (Φ f)) (hΦ' : ∀ g f, Φ' (σ' g f) = ρ g (Φ' f))
    (hproj : ∀ f, ∃ a, ∀ f', inner ℂ (Φ f - Φ' a) (Φ' f') = 0) :
    (∀ f f', inner ℂ (Φ f) (Φ' f') = 0) ∨ ∃ T : X ≃ₗ[ℂ] X', ∀ g f, T (σ g f) = σ' g (T f) := by
  have adj : ∀ g z y, inner ℂ (ρ g z) y = inner ℂ z (ρ g⁻¹ y) := by
    intro g z y
    have e2 : y = ρ g (ρ g⁻¹ y) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    conv_lhs => rw [e2]
    rw [hunit]
  let W : Submodule ℂ X :=
    { carrier := {f | ∀ f', inner ℂ (Φ f) (Φ' f') = 0}
      zero_mem' := fun f' => by simp
      add_mem' := fun {a b} ha hb f' => by rw [map_add, inner_add_left, ha, hb, add_zero]
      smul_mem' := fun c a ha f' => by rw [map_smul, inner_smul_left, ha, mul_zero] }
  have hWinv : ∀ g, ∀ f ∈ W, σ g f ∈ W := by
    intro g f hf f'
    rw [hΦ, adj, ← hΦ']
    exact hf _
  rcases hirr W hWinv with hW | hW
  swap
  · left
    intro f f'
    have : f ∈ W := hW ▸ Submodule.mem_top
    exact this f'
  have hkinv : ∀ g, ∀ f ∈ LinearMap.ker Φ', σ' g f ∈ LinearMap.ker Φ' := by
    intro g f hf
    rw [LinearMap.mem_ker] at hf ⊢
    rw [hΦ', hf, map_zero]
  rcases hirr' _ hkinv with hk | hk
  swap
  · left
    intro f f'
    have : f' ∈ LinearMap.ker Φ' := hk ▸ Submodule.mem_top
    rw [LinearMap.mem_ker.1 this, inner_zero_right]
  choose t ht using hproj
  have uniq : ∀ f a b, (∀ f', inner ℂ (Φ f - Φ' a) (Φ' f') = 0) → (∀ f', inner ℂ (Φ f - Φ' b) (Φ' f') = 0) → a = b := by
    intro f a b ha hb
    have h0 : inner ℂ (Φ' (a - b)) (Φ' (a - b)) = 0 := by
      have : Φ' (a - b) = (Φ f - Φ' b) - (Φ f - Φ' a) := by rw [map_sub]; abel
      have e : ∀ z, inner ℂ (Φ' (a - b)) (Φ' z) = 0 := fun z => by
        rw [this, inner_sub_left, ha, hb, sub_zero]
      exact e (a - b)
    have h1 : a - b ∈ LinearMap.ker Φ' := inner_self_eq_zero.1 h0
    rw [hk, Submodule.mem_bot] at h1
    exact sub_eq_zero.1 h1
  let T : X →ₗ[ℂ] X' :=
    { toFun := t
      map_add' := fun f g => uniq (f + g) _ _ (ht _) (fun f' => by
        have : Φ (f + g) - Φ' (t f + t g) = (Φ f - Φ' (t f)) + (Φ g - Φ' (t g)) := by
          rw [map_add, map_add]; abel
        rw [this, inner_add_left, ht, ht, add_zero])
      map_smul' := fun c f => uniq (c • f) _ _ (ht _) (fun f' => by
        have : Φ (c • f) - Φ' ((RingHom.id ℂ c) • t f) = c • (Φ f - Φ' (t f)) := by
          rw [map_smul, map_smul, RingHom.id_apply, smul_sub]
        rw [this, inner_smul_left, ht, mul_zero]) }
  have hTW : ∀ f, T f = 0 → f ∈ W := by
    intro f h f'
    have h1 := ht f f'
    have h2 : t f = 0 := h
    rw [h2, map_zero, sub_zero] at h1
    exact h1
  have hTeq : ∀ g f, T (σ g f) = σ' g (T f) := by
    intro g f
    refine uniq (σ g f) _ _ (ht _) (fun f' => ?_)
    have h2 : Φ (σ g f) - Φ' (σ' g (T f)) = ρ g (Φ f - Φ' (t f)) := by
      rw [hΦ, hΦ', map_sub]; rfl
    rw [h2, adj, ← hΦ']
    exact ht _ _
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    rw [← hW]
    exact hTW f hf
  have hrinv : ∀ g, ∀ f ∈ LinearMap.range T, σ' g f ∈ LinearMap.range T := by
    rintro g _ ⟨f, rfl⟩
    exact ⟨σ g f, hTeq g f⟩
  rcases hirr' _ hrinv with hr | hr
  · left
    intro f f'
    have : T f ∈ LinearMap.range T := ⟨f, rfl⟩
    rw [hr, Submodule.mem_bot] at this
    exact hTW f this f'
  · right
    exact ⟨LinearEquiv.ofBijective T ⟨hinj, LinearMap.range_eq_top.1 hr⟩, hTeq⟩
end GlobalTheory.IsotOrth
