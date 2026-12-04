-- Prove2me | solution 1 for GlobalTheory.HaarMat.exists_haar_intMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:05:53.047093+00:00
-- url     : https://prove2.me/submissions/aca829cc-897d-4e39-9c39-02cba6813864

import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HaarMat
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD Topology
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
namespace GlobalTheory.HaarMat
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)) (n m : ℕ),
    letI : MeasurableSpace (P.adicCompletion L) := borel _;
    ∃ ν : Measure (Matrix (Fin n) (Fin m) (P.adicCompletion L)),
      ν.IsAddLeftInvariant ∧ SFinite ν ∧ ν (intMat (OP P) n m) = 1 := by
  intro L _ _ P n m
  letI : MeasurableSpace (P.adicCompletion L) := borel _
  haveI : BorelSpace (P.adicCompletion L) := ⟨rfl⟩
  haveI : BorelSpace (Matrix (Fin n) (Fin m) (P.adicCompletion L)) :=
    inferInstanceAs (BorelSpace (Fin n → Fin m → P.adicCompletion L))
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin m) (P.adicCompletion L)) :=
    (isCompact_intMat P n m).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_intMat P n m).mem_nhds fun i j => (OP P).zero_mem)
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin m) (P.adicCompletion L)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin m → P.adicCompletion L))
  haveI : SigmaCompactSpace (Matrix (Fin n) (Fin m) (P.adicCompletion L)) := inferInstance
  haveI : SigmaFinite (Measure.addHaarMeasure (intMatK P n m)) := inferInstance
  refine ⟨Measure.addHaarMeasure (intMatK P n m), inferInstance, inferInstance,
    Measure.addHaarMeasure_self⟩
end GlobalTheory.HaarMat
