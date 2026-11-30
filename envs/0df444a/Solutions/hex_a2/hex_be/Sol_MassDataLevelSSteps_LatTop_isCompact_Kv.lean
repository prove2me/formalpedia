-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.isCompact_Kv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:50.095568+00:00
-- url     : https://prove2.me/submissions/33668961-c1a2-4804-a7cc-3cab26b35d60

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Theorems.hex_dd.hex_8e.Thm_MassDataLevelSSteps_LatTop_isCompact_kloc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤)
  (hfg : L.FG)
include hL hfg
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) :
    IsCompact (Kv σ J (L : Set (Fin n → E)) v) :=
  have : LocallyCompactSpace (Fv F v) :=
    (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))
  (isClosed_HR (Fv F v) σ J).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_kloc v L hL hfg)
end MassDataLevelSSteps.LatTop
