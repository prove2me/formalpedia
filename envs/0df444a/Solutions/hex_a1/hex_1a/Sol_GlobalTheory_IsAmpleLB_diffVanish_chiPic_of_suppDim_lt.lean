-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.diffVanish_chiPic_of_suppDim_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:20:59.070662+00:00
-- url     : https://prove2.me/submissions/24776135-5d9e-4cc7-aa23-bc72aab8595d

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Theorems.hex_b9.hex_32.Thm_GlobalTheory_bwdDiff_chiPic_eq_chiPic_cut
import Theorems.hex_37.hex_ef.Thm_GlobalTheory_IsAmpleLB_exists_sub_of_mono_cutHom
import Theorems.hex_d7.hex_32.Thm_GlobalTheory_QCoh_suppDim_lt_zero_iff
import Theorems.hex_2e.hex_d6.Thm_GlobalTheory_Twist_isZero_twist_iff
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_chi_eq_zero_of_isZero
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_diffVanish_of_generators
import Theorems.hex_d5.hex_22.Thm_GlobalTheory_diffVanish_zero_iff
import Theorems.hex_0f.hex_80.Thm_GlobalTheory_suppDim_cut_add_one_le
import Theorems.hex_3a.hex_50.Thm_P2M_GlobalTheory_multiDiff_cons__e9b475c9a4ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution [IsLocallyNoetherian X] {A : LB X}
    (hA : IsAmpleLB A) [IsFiniteQC F] (h : FiniteCohTwists k F) {n : ℕ} (hn : suppDim F < n) :
    DiffVanish n (chiPic k F) := by
  induction n generalizing F with
  | zero =>
    rw [diffVanish_zero_iff]
    funext c
    obtain ⟨M, hM, rfl⟩ := cls_surj c
    exact chi_eq_zero_of_isZero k ((isZero_twist_iff hM).2 (suppDim_lt_zero_iff.1 hn))
  | succ n ih =>
    refine diffVanish_of_generators
      (S := {c | ∃ (L : LB X) (hL : L.IsLB) (s : L.Sec), Mono (cutHom F hL s) ∧ c = cls L hL})
      (eq_top_iff.2 fun c _ ↦ ?_) fun g hg ↦ ?_
    · obtain ⟨P, Q, hP, hQ, s, t, hs, ht, rfl⟩ := hA.exists_sub_of_mono_cutHom F c
      exact sub_mem (AddSubgroup.subset_closure ⟨P, hP, s, hs, rfl⟩)
        (AddSubgroup.subset_closure ⟨Q, hQ, t, ht, rfl⟩)
    · obtain ⟨L, hL, s, hs, e⟩ := hg 0
      rw [← Fin.cons_self_tail g, multiDiff_cons', e, bwdDiff_chiPic_eq_chiPic_cut hL s h]
      refine ih (h.cut hL s) ?_ _
      have := (suppDim_cut_add_one_le F hL s).trans_lt hn
      by_contra hc
      rw [not_lt] at hc
      refine this.not_ge ?_
      push_cast
      exact add_le_add_left hc 1
end IsAmpleLB
end GlobalTheory
