-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.blockUpper_le_normalizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:24.91453+00:00
-- url     : https://prove2.me/submissions/3ddf3716-d44a-4d38-a660-0bc5db14ccc5

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
import Theorems.hex_92.hex_c7.Thm_DiscreteGroups_sglob_DzLc_conj_mem_unipRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution (b : Fin N → ℕ) :
    GroundTheory.Automorphic.Iwasawa.blockUpper F N b ≤
      Subgroup.normalizer (GlobalTheory.FiniteGL.unipRadical F b : Set (GL (Fin N) F)) := by
  intro p hp
  refine Subgroup.mem_normalizer_iff.2 fun u => ⟨fun hu => conj_mem_unipRadical hp hu, fun hu => ?_⟩
  have hp' : p⁻¹ ∈ GroundTheory.Automorphic.Iwasawa.blockUpper F N b := inv_mem hp
  have := conj_mem_unipRadical hp' hu
  have e : p⁻¹ * (p * u * p⁻¹) * p⁻¹⁻¹ = u := by group
  rwa [e] at this
end DiscreteGroups.sglob.DzLc
