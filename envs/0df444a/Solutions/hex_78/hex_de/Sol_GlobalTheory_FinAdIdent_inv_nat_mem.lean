-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.inv_nat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:13.395489+00:00
-- url     : https://prove2.me/submissions/2688e069-e598-410e-a15d-775697a5810f

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.FinAdIdent
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {N : ℕ} (hN : (N : 𝓞 F) ∉ v.asIdeal) :
    (N : v.adicCompletion F) ≠ 0 ∧ (N : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := by
  have h1 : Valued.v (N : v.adicCompletion F) = 1 := by
    rw [← map_natCast (algebraMap F (v.adicCompletion F)), Formalism.UG.P.levelaf_valued_algebraMap,
      ← map_natCast (algebraMap (𝓞 F) F)]
    refine le_antisymm (v.valuation_le_one _) (not_lt.1 fun h => hN ?_)
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v _).1 h
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, map_zero] at h1
    exact zero_ne_one h1
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, h1, inv_one]
end GlobalTheory.FinAdIdent
