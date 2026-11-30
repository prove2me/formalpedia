-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_hom_span_966d2ec6b949
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:07.905422+00:00
-- url     : https://prove2.me/submissions/0cb1b282-7698-4c38-be90-8530996ee383

import Mathlib
import Definitions.hex_82.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltSt
import Definitions.hex_7e.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltKernelSt
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_32.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubvarDrop
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
import Theorems.hex_1c.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_homogeneousComponent_mul_mem_span_6b158140475f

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
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
variable {S : Type u} [CommRing S] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
theorem _root_.solution {T : Set (Poly S N)} (hT : ∀ g ∈ T, ∃ e, g.IsHomogeneous e) :
    ∀ f ∈ Ideal.span T, ∀ d : ℕ, homogeneousComponent d f ∈ Ideal.span T := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    intro d
    obtain ⟨e, he⟩ := hT g hg
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr he)]
    split_ifs
    · exact Ideal.subset_span hg
    · exact zero_mem _
  | zero => intro d; simp
  | add a b _ _ ha hb => intro d; rw [map_add]; exact add_mem (ha d) (hb d)
  | smul r a _ ha =>
    intro d
    classical
    change homogeneousComponent d (r * a) ∈ _
    rw [← sum_homogeneousComponent a, Finset.mul_sum, map_sum]
    refine Ideal.sum_mem _ fun m _ => ?_
    exact (Ideal.span_singleton_le_iff_mem _).mpr (ha m)
      (homogeneousComponent_mul_mem_span (homogeneousComponent_isHomogeneous m a) r d)
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
