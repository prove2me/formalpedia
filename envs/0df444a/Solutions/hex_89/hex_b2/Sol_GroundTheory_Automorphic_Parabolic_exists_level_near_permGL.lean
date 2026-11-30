-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_level_near_permGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:27.196552+00:00
-- url     : https://prove2.me/submissions/86ffb36d-a4ef-477b-87ec-4c24f3dd20b6

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_9d.hex_63.Thm_GroundTheory_Automorphic_Parabolic_exists_nhds_inter_doubleCoset_subset
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
include hYo hCY
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (J : ℕ) :
    ∃ J' ≥ J, ∀ k ∈ congruenceSubgroup F n J', permGL F w * k ∈ Y ∧
      (permGL F w * k ∈ doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
        (blockUpper F n γ) →
      ∃ p ∈ blockUpper F n β, p ∈ congruenceSubgroup F n J ∧
        ∃ q ∈ blockUpper F n γ, q ∈ congruenceSubgroup F n J ∧ permGL F w * k = p * permGL F w * q) := by
  set C := doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F)) (blockUpper F n γ)
  have hCl : IsLocallyClosed C := ⟨Y, closure C, hYo, isClosed_closure, by rw [inter_comm, hCY]⟩
  have hw : permGL F w ∈ C := mem_doubleCoset_self _ _ _
  have hwY : permGL F w ∈ Y := by
    have : permGL F w ∈ closure C ∩ Y := by rw [hCY]; exact hw
    exact this.2
  have hKJ : (congruenceSubgroup F n J : Set (GL (Fin n) F)) ∈ 𝓝 (1 : GL (Fin n) F) :=
    (isOpen_congruenceSubgroup F n J).mem_nhds (congruenceSubgroup F n J).one_mem
  obtain ⟨V, hV, hVC⟩ := exists_nhds_inter_doubleCoset_subset (Measures.isClosed_blockUpper F n β)
    (Measures.isClosed_blockUpper F n γ) hCl hw hKJ hKJ
  have hVY : V ∩ Y ∈ 𝓝 (permGL F w) := Filter.inter_mem hV (hYo.mem_nhds hwY)
  have h1 : (fun k => permGL F w * k) ⁻¹' (V ∩ Y) ∈ 𝓝 (1 : GL (Fin n) F) := by
    apply (continuous_const_mul (permGL F w)).continuousAt.preimage_mem_nhds
    simpa using hVY
  obtain ⟨J₁, -, hJ₁⟩ := (hasBasis_nhds_one F n).mem_iff.1 h1
  refine ⟨max J J₁, le_max_left _ _, fun k hk => ?_⟩
  have hk₁ : k ∈ congruenceSubgroup F n J₁ := congruenceSubgroup_antitone F n (le_max_right _ _) hk
  have hkV := hJ₁ hk₁
  refine ⟨hkV.2, fun hkC => ?_⟩
  obtain ⟨p, hp, hpJ, q, hq, hqJ, he⟩ := hVC _ hkV.1 hkC
  exact ⟨p, hp, hpJ, q, hq, hqJ, he⟩
end GroundTheory.Automorphic.Parabolic
