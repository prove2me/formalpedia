-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:32.424948+00:00
-- url     : https://prove2.me/submissions/c128bc30-66b9-49bf-af21-57e8af021183

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_64.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_isCoeffAt_of_frame
import Theorems.hex_7b.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c
import Theorems.hex_38.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_li
import Theorems.hex_38.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_frame
import Theorems.hex_c5.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_ne__17dc471dedb2
import Theorems.hex_7e.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_ne__75d5f0ce5636

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
open CptModel
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution : IsLineGenOn (line ![2, 0]) (line ![0, 1]) 1 1 (exteriorPower.ιMulti ℚ 1 ![![2, 0]])
    (exteriorPower.ιMulti ℚ 1 ![![0, 1]]) Set.univ := by
  refine ⟨ιMulti_ne_zero (li ne₀), ιMulti_ne_zero (li ne₁), fun x _ => ?_⟩
  have h := isCoeffAt_of_frame (frame ne₀ x) (frame ne₁ x) (one_ne_zero) (one_ne_zero)
  rwa [one_smul, one_smul, div_one] at h
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
