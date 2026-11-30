-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_short_complex_exact_iff_locally_surjective_on_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:02:29.540474+00:00
-- url     : https://prove2.me/submissions/4cc42219-dbd4-4920-accf-718d4247e656

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_10.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKern
import Definitions.hex_a8.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKernel
import Theorems.hex_7e.hex_a1.Thm_LateralTheory_EtaleFoundations_etale_sheaf_sections_map_comp_hom
import Theorems.hex_e5.hex_0d.Thm_LateralTheory_EtaleFoundations_sec_map_res
import Theorems.hex_4f.hex_90.Thm_LateralTheory_EtaleFoundations_kernel_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : EtaleShortComplexExactIffLocallySurjectiveOnKernel := by
  intro R _ S
  rw [S.exact_iff_epi_kernel_lift, ← Sheaf.isLocallySurjective_iff_epi']
  have hl : ∀ {V : Scheme.{0}} (a : Sec S.X₁ V),
      Sec.map (kernel.ι S.g) (Sec.map (kernel.lift S.g S.f S.zero) a) = Sec.map S.f a := by
    intro V a; rw [← etale_sheaf_sections_map_comp_hom, kernel.lift_ι]
  constructor
  · intro h U b hb
    obtain ⟨k, rfl⟩ := (kernel_sec S.g U).2 b hb
    refine ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology (kernel.lift S.g S.f S.zero).hom (U := op U) k, ?_⟩
    rintro V g ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← hl t, show Sec.map (kernel.lift S.g S.f S.zero) t = Sec.res g k from ht, sec_map_res]
  · intro h
    constructor
    intro U k
    obtain ⟨T, hT, hTa⟩ := h U (Sec.map (kernel.ι S.g) k)
      (by rw [← etale_sheaf_sections_map_comp_hom, kernel.condition]; rfl)
    refine Scheme.etaleTopology.superset_covering ?_ hT
    intro V g hg
    obtain ⟨a, ha⟩ := hTa V g hg
    refine ⟨a, (kernel_sec S.g V).1 ?_⟩
    exact (hl a).trans (ha.trans (sec_map_res _ _ _).symm)
end LateralTheory.EtaleFoundations
