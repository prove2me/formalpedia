-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KK.kFin_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:49.106481+00:00
-- url     : https://prove2.me/submissions/92385659-a224-42e0-aff9-4a046b97fb3b

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_df.hex_a6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinC
import Definitions.hex_58.hex_55.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FinLevel
import Definitions.hex_19.hex_99.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_CompactStandardSubgroup_KCptPf
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_bb.hex_8d.Thm_GroundTheory_LocalField_finiteDimensional_of_le
import Theorems.hex_7f.hex_c1.Thm_GroundTheory_PAdicHodge_finiteDimensional_of_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
variable {d}
namespace PositivityTheory.SiegelWeilFormula.KK
theorem _root_.solution {Φ : d.Fn} (h : Φ ∈ kfS d) : d.KFin Φ := by
  obtain ⟨N, _, h0, h1, h2⟩ := h
  refine ⟨h0 h1, Submodule.finiteDimensional_of_le (S₂ := N) (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨k, rfl⟩
  exact h2 k.1 k.2 Φ h1
end PositivityTheory.SiegelWeilFormula.KK
