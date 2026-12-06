-- Prove2me | solution 1 for GlobalTheory.MomT.ThShape.two_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:39.434288+00:00
-- url     : https://prove2.me/submissions/fe4216e9-1707-4c48-9b0f-7da9660cd0ec

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_MomT_ThShape_coc_int_twO
import Theorems.hex_20.hex_ca.Thm_GlobalTheory_MomT_ThShape_coc_neg_sub
import Theorems.hex_9c.hex_6b.Thm_GlobalTheory_MomT_ThShape_expS_cases
import Theorems.hex_4f.hex_9c.Thm_GlobalTheory_MomT_ThShape_expS_conj
import Theorems.hex_4d.hex_b0.Thm_GlobalTheory_MomT_ThShape_mem_of_inv_smul
import Theorems.hex_55.hex_d1.Thm_GlobalTheory_MomT_ThShape_mem_twO
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_MomT_ThShape_nat_smul_mem
import Theorems.hex_a7.hex_e5.Thm_GlobalTheory_T_heisenbergCocycleForm_integral_selfDual
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem solution (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') (hS : ∀ P ∈ S, conjPrime₂ P ∉ S)
    {c c' D : ℕ} (hc : 0 < c) (hc' : 0 < c') (hD : 0 < D) {s t : HomE X.E a b}
    (hs : s ∈ halfAO S (per A N N') c') (ht : t ∈ halfAO S (per A N N') D)
    (h : ∀ P ∈ S, (c : X.E)⁻¹ • (t - s) ∈ localization₂ P.asIdeal (per A N N')) :
    t - s ∈ halfBO S (per A N N') c ∧ ∃ n : ℤ, coc A (-t) (t - s) = n := by
  have hs' := (mem_twO _ _ _ _).1 hs
  have ht' := (mem_twO _ _ _ _).1 ht
  constructor
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    have h1 := hs' Q
    have h2 := ht' Q
    rcases expS_cases S hS Q with ⟨hQ, e1, -⟩ | ⟨-, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, zpow_one]; exact h Q hQ
    · rw [e1, neg_neg, zpow_one] at h1 h2
      rw [e1, zpow_neg, inv_inv, zpow_one]
      exact nat_smul_mem (sub_mem (mem_of_inv_smul hD h2) (mem_of_inv_smul hc' h1)) c
    · rw [e1, neg_zero, zpow_zero] at h1 h2
      rw [e1, zpow_zero, smul_sub]
      exact sub_mem h2 h1
  · obtain ⟨n₁, h₁⟩ := coc_int_twO A hX hδ hL hD (fun Q => by rw [expS_conj hS]) ht ht
    obtain ⟨n₂, h₂⟩ : ∃ n : ℤ, coc A t s = n := by
      refine (GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hL).2.2 t s fun Q => ?_
      have h1 := hs' Q
      have h2 := ht' Q
      have h3 := hs' (conjPrime₂ Q)
      have h4 := ht' (conjPrime₂ Q)
      rcases expS_cases S hS Q with ⟨hQ, e1, e2⟩ | ⟨hQ, e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, zpow_neg, inv_inv, zpow_one] at h1
        rw [e2, neg_neg, zpow_one] at h3
        refine ⟨(c' : X.E)⁻¹, inv_ne_zero (Nat.cast_ne_zero.2 hc'.ne'), ?_, ?_⟩
        · have := add_mem h1 (nat_smul_mem (mem_of_inv_smul hc (h Q hQ)) c')
          rwa [← smul_add, add_sub_cancel, ← inv_inv (c' : X.E)] at this
        · rwa [star_inv₀, star_natCast]
      · rw [e1, neg_neg, zpow_one] at h2
        rw [e2, zpow_neg, inv_inv, zpow_one] at h4
        refine ⟨(D : X.E), Nat.cast_ne_zero.2 hD.ne', h2, ?_⟩
        have := sub_mem h4 (nat_smul_mem (mem_of_inv_smul hc (h _ hQ)) D)
        rwa [← smul_sub, sub_sub_cancel, ← star_natCast (R := X.E) D] at this
      · rw [e1, neg_zero, zpow_zero] at h2
        rw [e2, neg_zero, zpow_zero, inv_one] at h3
        exact ⟨1, one_ne_zero, h2, by rwa [star_one]⟩
    exact ⟨n₂ - n₁, by rw [coc_neg_sub, h₁, h₂]; push_cast; ring⟩
