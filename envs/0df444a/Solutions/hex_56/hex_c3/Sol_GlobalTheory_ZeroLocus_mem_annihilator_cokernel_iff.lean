-- Prove2me | solution 1 for GlobalTheory.ZeroLocus.mem_annihilator_cokernel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:08.23574+00:00
-- url     : https://prove2.me/submissions/432f7d1c-6138-4987-bdd7-d8096cc8c830

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_54.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingLocusClosedSubscheme
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory GlobalTheory.ZeroLocus
variable {Y T : Scheme.{0}} {G Q : Y.Modules}
namespace GlobalTheory.ZeroLocus
theorem _root_.solution (u : G ⟶ Q) [G.IsQuasicoherent] [Q.IsQuasicoherent]
    {U : Y.Opens} (hU : IsAffineOpen U) {e : Fin 1 → Γ(Q, U)} (he : IsFrame e) (a : Γ(Y, U)) :
    a ∈ Module.annihilator Γ(Y, U) Γ(cokernel u, U) ↔ ∃ t, u.app U t = a • e 0 := by
  have hex := QCoh.exact_cokernel_π_app u hU
  have hsur := QCoh.surjective_cokernel_π_app u hU
  have hsm (b : Γ(Y, U)) (s : Γ(Q, U)) :
      (cokernel.π u).app U (b • s) = b • (cokernel.π u).app U s :=
    Scheme.Modules.Hom.app_smul _ b s
  rw [Module.mem_annihilator]
  constructor
  · intro H
    refine (hex _).1 ?_
    rw [hsm]
    exact H _
  · rintro ⟨t, ht⟩ m
    obtain ⟨s, rfl⟩ := hsur m
    have h0 : a • (cokernel.π u).app U (e 0) = 0 := by
      rw [← hsm]
      exact (hex _).2 ⟨t, ht⟩
    have hs := (he.basis le_rfl).sum_repr s
    rw [Fin.sum_univ_one, IsFrame.basis_apply, resM_self] at hs
    rw [← hs, hsm, smul_comm, h0, smul_zero]
end GlobalTheory.ZeroLocus
