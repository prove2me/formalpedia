-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:39.003443+00:00
-- url     : https://prove2.me/submissions/90fb24cb-4e2d-4505-b782-843ea373410a

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same
import Theorems.hex_53.hex_e3.Thm_GroundTheory_Global_exists_forall_mul_mem_of_mem_nhds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Additive
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F))
    (hU : ∀ v ∈ S, IsOpen (U v) ∧ (0 : v.adicCompletion F) ∈ U v) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 F), ∀ o ∈ v.adicCompletionIntegers F,
      (v ∈ S → algebraMap F (v.adicCompletion F) (d : F) * o ∈ U v) ∧
      (v ∉ S → algebraMap F (v.adicCompletion F) (d : F) * o ∈ v.adicCompletionIntegers F) := by
  classical
  let W : Set (FiniteAdeleRing (𝓞 F) F) :=
    {a | ∀ v, v ∉ S → a v ∈ v.adicCompletionIntegers F} ∩ ⋂ v ∈ S, {a | a v ∈ U v}
  have hWo : IsOpen W := by
    refine IsOpen.inter ?_ (isOpen_biInter_finset fun v hv => ?_)
    · exact RestrictedProduct.isOpen_forall_imp_mem fun v => Valued.isOpen_valuationSubring _
    · exact (hU v hv).1.preimage (RestrictedProduct.continuous_eval v)
  have hW0 : (0 : FiniteAdeleRing (𝓞 F) F) ∈ W := by
    refine ⟨fun v _ => zero_mem _, Set.mem_iInter₂.2 fun v hv => (hU v hv).2⟩
  obtain ⟨d, hd0, hd⟩ := GroundTheory.Global.exists_forall_mul_mem_of_mem_nhds (hWo.mem_nhds hW0)
  refine ⟨d, hd0, fun v o ho => ?_⟩
  have hmem : singleV F v o ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F := by
    intro v'
    by_cases h : v' = v
    · subst h
      have : (singleV F v' o) v' = o := StrongApprox.evalV_single_same v' o
      rw [this]; exact ho
    · have : (singleV F v o) v' = 0 := StrongApprox.evalV_single_ne h o
      rw [this]; exact zero_mem _
  have hval : (algebraMap F (FiniteAdeleRing (𝓞 F) F) (d : F) * singleV F v o) v =
      algebraMap F (v.adicCompletion F) (d : F) * o := by
    have h2 : (singleV F v o) v = o := StrongApprox.evalV_single_same v o
    have h1 : (algebraMap F (FiniteAdeleRing (𝓞 F) F) (d : F) * singleV F v o) v =
        algebraMap F (v.adicCompletion F) (d : F) * (singleV F v o) v := rfl
    rw [h1, h2]
  have hWd := hd _ hmem
  rw [← hval]
  exact ⟨fun hv => Set.mem_iInter₂.1 hWd.2 v hv, fun hv => hWd.1 v hv⟩
end GlobalTheory.CompanionTheory.PlaneSA.Additive
