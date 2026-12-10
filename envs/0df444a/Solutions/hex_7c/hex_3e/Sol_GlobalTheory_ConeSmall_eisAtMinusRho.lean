-- Prove2me | solution 1 for GlobalTheory.ConeSmall.eisAtMinusRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T12:49:14.089059+00:00
-- url     : https://prove2.me/submissions/8da6f592-d206-4d7b-9eb5-2a5e626e4cb7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_4a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingStatement
import Definitions.hex_22.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyUniformModerateGrowth
import Definitions.hex_aa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRhoOfCore
import Definitions.hex_d1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingAltBis
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRho
import Theorems.hex_29.hex_db.Thm_GlobalTheory_EisRes_eisCore_of_kazhdanPatterson
import Theorems.hex_b1.hex_de.Thm_GlobalTheory_EisReduce_eisAtMinusRho_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ConeSmall
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ConeSmall.EisAtMinusRho := fun hK =>
  GlobalTheory.EisReduce.eisAtMinusRho_of_core (GlobalTheory.EisRes.eisCore_of_kazhdanPatterson hK)
end GlobalTheory.ConeSmall
