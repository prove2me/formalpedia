-- Prove2me | solution 1 for GroundTheory.Global.exists_intermediateField_range_ideleClassNorm_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:30:24.389807+00:00
-- url     : https://prove2.me/submissions/06192828-f943-4c81-9efa-720861d9c945

import Mathlib
import Definitions.hex_02.hex_cc.Def_GroundTheory_GlobalFields_ExistenceTheorem_KummerNorm
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_53.hex_b2.Def_GroundTheory_GlobalFields_ExistenceTheorem_Kummer
import Theorems.hex_5d.hex_da.Thm_GroundTheory_Global_range_ideleClassNorm_fixedField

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup IntermediateField
  GroundTheory.ProfCoh
open scoped NumberField.AdeleRing
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] {M : Type*} [Field M] [NumberField M] [Algebra K M]
  [IsAbelianGalois K M]
namespace GroundTheory.Global
theorem _root_.solution (N : Subgroup (IdeleClassGroup K))
    (hN : (ideleClassNorm K M).range ≤ N) :
    ∃ L : IntermediateField K M, (ideleClassNorm K L).range = N :=
  ⟨_, range_ideleClassNorm_fixedField N hN⟩
end GroundTheory.Global
