-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_idealMod_of_mul_mem_aaa906f21219
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:40:50.636128+00:00
-- url     : https://prove2.me/submissions/09d9d6e7-d54e-48a5-8faa-a5f875aebb65

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Theorems.hex_7f.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_frac_of_mem_idealMod_bc5bd4f012d9
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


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
theorem _root_.solution {J₁ pp : Ideal (Poly S N)} (hJ : primeOf (S := S) x ≤ J₁)
    {g : Poly S N} {e : ℕ} (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e)
    {I : Chart x} {i : Fin (N + 1)} (hi : i ∈ I.1) (a : chartRing S x I)
    (ha : (a : Ω) * (aeval x g / x i ^ e) ∈ idealMod J₁ I) : (a : Ω) ∈ idealMod pp I := by
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
  obtain ⟨f, s, d, hs, hf, hsd, haf⟩ := a.2
  have hs0 := eval_ne_zero_of_mem_monos I hs
  rw [haf] at ha ⊢
  obtain ⟨h, t, d', hh, ht, hhd, htd, heq⟩ := exists_frac_of_mem_idealMod ha
  have ht0 := eval_ne_zero_of_mem_monos I ht
  have hP : f * g * t - h * s * X i ^ e ∈ primeOf (S := S) x := by
    have h2 : (h * s * X i ^ e : Poly S N).IsHomogeneous (d + e + d') := by
      have := (hhd.mul hsd).mul (isHomogeneous_X_pow (R := S) i e)
      rwa [show d' + d + e = d + e + d' by ring] at this
    refine (mem_primeOf_of_isHomogeneous x (((hf.mul hg).mul htd).sub h2)).mpr ?_
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hs0 (pow_ne_zero _ hxi)) ht0] at heq
    simp only [map_sub, map_mul, map_pow, aeval_X]
    linear_combination heq
  have hfg : f * t * g ∈ J₁ := by
    have h1 : h * s * X i ^ e ∈ J₁ := J₁.mul_mem_right _ (J₁.mul_mem_right _ hh)
    have := J₁.add_mem (hJ hP) h1
    rwa [sub_add_cancel, mul_right_comm] at this
  refine Submodule.subset_span ⟨f * t, s * t, d + d', (hpp _).mpr hfg, mul_mem hs ht,
    hf.mul htd, hsd.mul htd, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_right _ _ ht0]
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
