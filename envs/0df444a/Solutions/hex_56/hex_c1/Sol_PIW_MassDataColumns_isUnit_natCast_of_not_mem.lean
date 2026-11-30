-- Prove2me | solution 1 for PIW.MassDataColumns.isUnit_natCast_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:57:33.669646+00:00
-- url     : https://prove2.me/submissions/157e7649-adc9-4b98-85d2-d81af19f8822

import Definitions.hex_1d.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelComponentsSurjective
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
namespace PIW.MassDataColumns
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hm : (m : 𝓞 F) ∉ v.asIdeal) : IsUnit ((m : v.adicCompletionIntegers F)) := by
  rw [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    ← map_natCast (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) m,
    IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact le_antisymm (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one v _)
    (not_lt.1 fun h => hm ((IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v _).1 h))
end PIW.MassDataColumns
