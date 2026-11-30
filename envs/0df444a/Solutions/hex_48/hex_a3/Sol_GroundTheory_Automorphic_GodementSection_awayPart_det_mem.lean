-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.awayPart_det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:01:26.387343+00:00
-- url     : https://prove2.me/submissions/d6a6ae66-e6f9-491e-9f38-bf21be983008

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_eb.hex_94.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_det
import Theorems.hex_33.hex_ff.Thm_GroundTheory_Automorphic_GodementSection_det_mem_units_of_mem_integralGL
import Theorems.hex_bb.hex_4f.Thm_GroundTheory_Global_mem_finiteIntegralUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    {g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hg : ∀ v ∉ S, glAt v g ∈ GLnLocal.integralGL (v.adicCompletion K) 2) :
    awayPart S (Matrix.GeneralLinearGroup.det g) ∈ finiteIntegralUnits K := by
  have hc : ∀ v, finiteComponent v (awayPart S (Matrix.GeneralLinearGroup.det g)) ∈
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
    intro v
    rw [finiteComponent_awayPart]
    split_ifs with hv
    · exact one_mem _
    · rw [finiteComponent_det]
      exact det_mem_units_of_mem_integralGL (hg v hv)
  refine (mem_finiteIntegralUnits K).2 fun v ↦ ?_
  have h := (Submonoid.mem_units_iff _ _).1 (hc v)
  have h2 : ((finiteComponent v (awayPart S (Matrix.GeneralLinearGroup.det g))⁻¹ :
      (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K := h.2
  exact ⟨h.1, h2⟩
end GroundTheory.Automorphic.GodementSection
