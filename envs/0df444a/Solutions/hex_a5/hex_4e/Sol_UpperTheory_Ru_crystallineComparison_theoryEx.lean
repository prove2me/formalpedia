-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.theoryEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:37.876002+00:00
-- url     : https://prove2.me/submissions/3dfeecd1-1982-4da0-b44d-c6fed632b287

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_85.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GFaceSnGCastSucc
import Definitions.hex_47.hex_d2.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCohomologyZeroEquivSectionsNatural
import Definitions.hex_0c.hex_08.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCoefficientEquivCohomologyOfElements
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TheoryEx
import Theorems.hex_45.hex_6a.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_ex__cb635a77bc0d
import Theorems.hex_b8.hex_af.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_ex__eb5d40255007
import Theorems.hex_85.hex_20.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_tPull_t__e65f4e3973dc
import Theorems.hex_59.hex_29.Thm_UpperTheory_Ru_crystallineComparison_Th_tPull_tMap
import Theorems.hex_00.hex_73.Thm_UpperTheory_Ru_crystallineComparison_Th_vanish
import Theorems.hex_64.hex_3d.Thm_UpperTheory_exists_coefficient_equiv_cohomology_of_elements
import Theorems.hex_25.hex_3e.Thm_UpperTheory_exists_cohomology_zero_equiv_sections_natural


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.TheoryEx := by
  intro C _
  obtain ⟨z, hz₁, hz₂⟩ := UpperTheory.exists_cohomology_zero_equiv_sections_natural C
  refine ⟨{ H := UpperTheory.Ru.crystallineComparison.Th.TH
            ab := fun _ _ _ => inferInstance
            pull := fun u F j => UpperTheory.Ru.crystallineComparison.Th.tPull u F j
            map := fun P _ _ α j => UpperTheory.Ru.crystallineComparison.Th.tMap P α j
            pull_map := fun u _ _ α j x => UpperTheory.Ru.crystallineComparison.Th.tPull_tMap u α j x
            δ := UpperTheory.Ru.crystallineComparison.Th.tδ
            pull_δ := fun u S h j x => UpperTheory.Ru.crystallineComparison.Th.tPull_tδ u S h j x
            ex₃ := UpperTheory.Ru.crystallineComparison.Th.ex₃
            ex₁ := UpperTheory.Ru.crystallineComparison.Th.ex₁
            zero := z
            zero_pull := hz₁
            zero_map := hz₂
            inj := UpperTheory.Ru.crystallineComparison.Th.vanish }, fun R _ F => ?_⟩
  obtain ⟨F', c, e, h₁, h₂⟩ := UpperTheory.exists_coefficient_equiv_cohomology_of_elements C R F
  exact ⟨F', c, e, h₁, h₂⟩
end UpperTheory.Ru.crystallineComparison
