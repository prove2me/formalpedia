-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.mem_allRad_of_tildeFrob_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:48:05.5819+00:00
-- url     : https://prove2.me/submissions/ecde89c0-1ea2-4943-b756-f59d9bfb533b

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_e8.hex_3d.Thm_GroundTheory_PAdicHodge_WABridge_mem_range_ofRad_of_le
import Theorems.hex_88.hex_b5.Thm_GroundTheory_PAdicHodge_WABridge_tildeFrobSymm_mem_range
import Theorems.hex_24.hex_28.Thm_GroundTheory_PAdicHodge_WABridge_tildeFrobSymm_mem_allRad
import Theorems.hex_c3.hex_13.Thm_GroundTheory_PAdicHodge_WABridge_exists_le_iterate_rootRadius
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {m : ℕ} (C : Matrix (Fin m) (Fin m) (𝓣).RobbaTilde)
    (hC : ∀ i j, C i j ∈ allRad p) (y : Fin m → (𝓣).RobbaTilde)
    (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) = ∑ j, C i j * y j) (i : Fin m) :
    y i ∈ allRad p := by
  obtain ⟨ρ₀, h₀⟩ : ∃ ρ₀ : Set.Ioo (0 : ℝ) 1, ∀ j, y j ∈ ((𝓣).ofRad ρ₀).range := by
    have key : ∀ s : Finset (Fin m), ∃ ρ₀ : Set.Ioo (0 : ℝ) 1,
        ∀ j ∈ s, y j ∈ ((𝓣).ofRad ρ₀).range := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨rhoMid p, by simp⟩
      | insert j s hj ih =>
        obtain ⟨ρ₁, h₁⟩ := ih
        obtain ⟨ρ₂, z, hz⟩ := (𝓣).exists_ofRad (y j)
        refine ⟨⟨min ρ₁ ρ₂, lt_min ρ₁.2.1 ρ₂.2.1, min_lt_of_left_lt ρ₁.2.2⟩, fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact mem_range_ofRad_of_le (min_le_right _ _) ⟨z, hz⟩
        · exact mem_range_ofRad_of_le (min_le_left _ _) (h₁ k hk)
    obtain ⟨ρ₀, h⟩ := key Finset.univ
    exact ⟨ρ₀, fun j => h j (Finset.mem_univ j)⟩
  have hstep : ∀ n : ℕ, ∀ j, y j ∈ ((𝓣).ofRad ((frob ℂ_[p] p).rootRadius^[n] ρ₀)).range := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih =>
      intro j
      rw [Function.iterate_succ_apply']
      have e : y j = ∑ k, (frob ℂ_[p] p).tildeFrobSymm (C j k) *
          (frob ℂ_[p] p).tildeFrobSymm (y k) := by
        conv_lhs => rw [← (frob ℂ_[p] p).tildeFrobSymm_tildeFrob (y j), hy j, map_sum]
        simp only [map_mul]
      rw [e]
      refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_ (tildeFrobSymm_mem_range (ih k))
      exact mem_allRad.1 (tildeFrobSymm_mem_allRad (hC j k)) _
  refine mem_allRad.2 fun ρ => ?_
  obtain ⟨n, hn⟩ := exists_le_iterate_rootRadius (p := p) ρ₀ ρ
  exact mem_range_ofRad_of_le hn (hstep n i)
end GroundTheory.PAdicHodge.WABridge
