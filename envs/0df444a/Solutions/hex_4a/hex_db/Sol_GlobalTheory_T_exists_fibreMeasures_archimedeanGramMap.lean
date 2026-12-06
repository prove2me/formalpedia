-- Prove2me | solution 1 for GlobalTheory.T.exists_fibreMeasures_archimedeanGramMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:46.285878+00:00
-- url     : https://prove2.me/submissions/10676feb-9e5f-4604-a1b6-26aa486313a4

import Mathlib
import Definitions.hex_35.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresArchimedeanGramMap
import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_6b.hex_23.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_GramDensityRealCoordinates
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_01.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_GramMapFibreExistence
import Definitions.hex_d9.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExInst
import Definitions.hex_4f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensGen
import Definitions.hex_f5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresArchimedeanGramMapStatement
import Theorems.hex_ba.hex_c2.Thm_GlobalTheory_ArchGramFibre_exists_fibreFamily


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M a : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ (μ : Measure (Fin a → Fin M → Ainf F ⊗[F] E)) (ν : Measure (HermR (Ainf F) σ a)),
      μ.IsAddHaarMeasure → ν.IsAddHaarMeasure →
      ∃ fib : HermR (Ainf F) σ a → Measure (Fin a → Fin M → Ainf F ⊗[F] E),
        IsFibreFamily μ (gramR (Ainf F) σ J) Subtype.val
          {X | LinearIndependent (Ainf F ⊗[F] E) X} ν Set.univ fib := by
  first | exact @GlobalTheory.ArchGramFibre.exists_fibreFamily | exact GlobalTheory.ArchGramFibre.exists_fibreFamily | (intros; apply GlobalTheory.ArchGramFibre.exists_fibreFamily <;> assumption)
end _root_.GlobalTheory.T
