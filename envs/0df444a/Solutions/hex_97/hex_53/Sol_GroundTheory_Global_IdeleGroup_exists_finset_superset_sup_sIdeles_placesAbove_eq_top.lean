-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.exists_finset_superset_sup_sIdeles_placesAbove_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:06.558134+00:00
-- url     : https://prove2.me/submissions/ae55331e-e019-441f-aa1d-c930178a6d54

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Theorems.hex_5d.hex_f8.Thm_GroundTheory_Global_IdeleGroup_exists_finset_sup_sIdeles_eq_top
import Theorems.hex_42.hex_d6.Thm_GroundTheory_Global_IdeleGroup_sup_sIdeles_eq_top_of_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (S : Set (HeightOneSpectrum (𝓞 K)))
omit [NumberField K]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution
    (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S ∧
      (diagonal L).range ⊔ sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤ := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_sup_sIdeles_eq_top (K := L)
  refine ⟨S₀ ∪ T.image (below K), Finset.subset_union_left,
    sup_sIdeles_eq_top_of_subset (fun w hw ↦ ?_) hT⟩
  exact Finset.mem_coe.2
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hw)))
end GroundTheory.Global.IdeleGroup
