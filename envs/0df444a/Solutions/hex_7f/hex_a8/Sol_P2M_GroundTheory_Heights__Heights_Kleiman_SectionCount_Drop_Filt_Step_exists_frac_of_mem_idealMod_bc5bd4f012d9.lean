-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_frac_of_mem_idealMod_bc5bd4f012d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:30:02.184051+00:00
-- url     : https://prove2.me/submissions/97cad65b-d421-46b3-82e9-32434ca5af2b

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
theorem _root_.solution {J : Ideal (Poly S N)} {I : Chart x} {z : Ω}
    (hz : z ∈ idealMod J I) : ∃ (h t : Poly S N) (d : ℕ), h ∈ J ∧ t ∈ monos I.1 ∧
      h.IsHomogeneous d ∧ t.IsHomogeneous d ∧ z = aeval x h / aeval x t := by
  refine Submodule.span_induction (p := fun z _ ↦ ∃ (h t : Poly S N) (d : ℕ), h ∈ J ∧
      t ∈ monos I.1 ∧ h.IsHomogeneous d ∧ t.IsHomogeneous d ∧ z = aeval x h / aeval x t)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨f, s, e, hf, hs, hfe, hse, rfl⟩
    exact ⟨f, s, e, hf, hs, hfe, hse, rfl⟩
  · exact ⟨0, 1, 0, J.zero_mem, one_mem _, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp⟩
  · rintro _ _ _ _ ⟨h, t, d, hh, ht, hhd, htd, rfl⟩ ⟨h', t', d', hh', ht', hhd', htd', rfl⟩
    refine ⟨h * t' + t * h', t * t', d + d', J.add_mem (J.mul_mem_right _ hh) (J.mul_mem_left _ hh'),
      mul_mem ht ht', (hhd.mul htd').add (htd.mul hhd'), htd.mul htd', ?_⟩
    rw [div_add_div _ _ (eval_ne_zero_of_mem_monos I ht) (eval_ne_zero_of_mem_monos I ht')]
    simp only [map_add, map_mul]
  · rintro a _ _ ⟨h, t, d, hh, ht, hhd, htd, rfl⟩
    obtain ⟨f, s, e, hs, hf, hse, ha⟩ := a.2
    refine ⟨f * h, s * t, e + d, J.mul_mem_left _ hh, mul_mem hs ht, hf.mul hhd, hse.mul htd, ?_⟩
    rw [chartRing_smul_def, ha, map_mul, map_mul, div_mul_div_comm]
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
