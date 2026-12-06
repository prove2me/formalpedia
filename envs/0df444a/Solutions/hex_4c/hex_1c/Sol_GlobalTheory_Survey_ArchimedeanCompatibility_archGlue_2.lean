-- Prove2me | solution 2 for GlobalTheory.Survey.ArchimedeanCompatibility.archGlue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:12.342057+00:00
-- url     : https://prove2.me/submissions/576f909a-fbb1-461e-b549-a8f4f990de95

import Mathlib
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing
import Theorems.hex_93.hex_94.Thm_GlobalTheory_UnitaryGlue_adelic_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ArchimedeanCompatibility
open GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma GlobalTheory.PrincCore
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Survey.ArchimedeanCompatibility
theorem _root_.solution {D : D7} (V : HSp D) : ArchGlue V := fun Ψ th h1 h2 =>
  ⟨((GlobalTheory.UnitaryGlue.adelic_glue D V).2 Ψ th h1 h2).2.1, ((GlobalTheory.UnitaryGlue.adelic_glue D V).2 Ψ th h1 h2).2.2.2⟩
end GlobalTheory.Survey.ArchimedeanCompatibility
