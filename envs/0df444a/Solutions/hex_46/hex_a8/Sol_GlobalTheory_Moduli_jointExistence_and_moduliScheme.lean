-- Prove2me | solution 1 for GlobalTheory.Moduli.jointExistence_and_moduliScheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:27.878045+00:00
-- url     : https://prove2.me/submissions/d76966ee-761f-4742-9545-2b280780fb0b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PartOneOfSemistableReductionPadicPolarized
import Definitions.hex_ca.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicField
import Definitions.hex_70.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliExistenceAndModuliScheme
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_6b.hex_f7.Thm_GlobalTheory_SS_semistableReductionSt
import Theorems.hex_29.hex_83.Thm_GlobalTheory_partI_of_semistableReduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Moduli
namespace GlobalTheory.Moduli
namespace _root_.GlobalTheory.Moduli
theorem _root_.solution : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.PartI ∧ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.N1ab :=
  ⟨_root_.GlobalTheory.partI_of_semistableReduction _root_.GlobalTheory.SS.semistableReductionSt,
    _root_.GlobalTheory.Moduli.moduli_scheme_exists⟩
end _root_.GlobalTheory.Moduli
end GlobalTheory.Moduli
